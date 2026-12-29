import Mathlib.Data.Finset.Card

/- A finite-horizon repair theorem. The static marriage solver, feasibility
   of one-period assignments and the pool update are parameters. No oracle
   for worst continuations or for dynamic stability is assumed. -/
namespace Repair

abbrev Now (I : Type) := I → Option I
abbrev Plan (I : Type) := List (Now I)
abbrev Trial (I : Type) := Now I × Plan I

structure Market (I S V : Type) [LinearOrder V] where
  base : V
  pairs : S → Finset (I × I)
  feasible : S → Now I → Prop
  next : S → Now I → S
  u : S → I → I → V
  delay : S → I → V → V
  safe : ∀ s i x, base ≤ x → base ≤ delay s i x

namespace Market
variable {I S V : Type} [LinearOrder V] (G : Market I S V)

def pay (s : S) : Plan I → I → V
  | [], _ => G.base
  | a :: p, i => match a i with
    | some j => G.u s i j
    | none => G.delay s i (pay (G.next s a) p i)

def score (s : S) (r : Trial I) := G.pay s (r.1 :: r.2)

theorem matched (s : S) (r : Trial I) (i j : I) (h : r.1 i = some j) :
    G.score s r i = G.u s i j := by simp [score, pay, h]

def wants (s : S) (a : Now I) (i j : I) : Prop :=
  ∀ k, a i = some k → G.u s i k < G.u s i j

/-- Only the usual static stable marriage specification on filtered lists. -/
def Static (s : S) (L : I → I → Prop) (a : Now I) : Prop :=
  G.feasible s a ∧
  (∀ i k, a i = some k → L i k) ∧
  ∀ i j, (i,j) ∈ G.pairs s → L i j → L j i →
    G.wants s a i j → G.wants s a j i → False

def Solver : Prop := ∀ s L, ∃ a, G.Static s L a

def exits (s : S) (a : Now I) : Prop :=
  G.feasible s a ∧
  (∀ i k, a i = some k → G.base ≤ G.u s i k) ∧
  ∀ i j, (i,j) ∈ G.pairs s → ∀ k l, a i = some k → a j = some l →
    G.u s i k < G.u s i j → G.u s j l < G.u s j i → False

def blocks (s : S) (r : Trial I) (e : I × I) : Prop :=
  G.score s r e.1 < G.u s e.1 e.2 ∧ G.score s r e.2 < G.u s e.2 e.1

/-- A conjecture adds the requirement that the particular agent waits. -/
def eligible (D : S → Plan I → Prop) (s : S) (r : Trial I) : Prop :=
  G.exits s r.1 ∧ D (G.next s r.1) r.2

def supported (D : S → Plan I → Prop) (s : S) (r : Trial I) : Prop :=
  ∀ i, ∃ q, G.eligible D s q ∧ q.1 i = none ∧ G.score s q i ≤ G.score s r i

def clear (s : S) (r : Trial I) : Prop :=
  ∀ e ∈ G.pairs s, ¬ G.blocks s r e

/-- Recursive stability: future stability, individual witnesses and no pair.
    Feasibility is imposed on the actual head, not static stability of all agents. -/
def Stable : Nat → S → Plan I → Prop
  | 0, _, p => p = []
  | _+1, _, [] => False
  | n+1, s, a :: p => G.feasible s a ∧ Stable n (G.next s a) p ∧
      G.supported (Stable n) s (a,p) ∧ G.clear s (a,p)

theorem individual (n : Nat) (s : S) (p : Plan I) (h : G.Stable n s p) (i : I) :
    G.base ≤ G.pay s p i := by
  induction n generalizing s p with
  | zero =>
    rw [Stable] at h
    simp [h, pay]
  | succ n ih =>
    cases p with
    | nil => exact False.elim h
    | cons a p =>
      rw [Stable] at h
      obtain ⟨q,hq,hi,hle⟩ := h.2.2.1 i
      apply le_trans _ hle
      unfold score
      rw [pay, hi]
      exact G.safe _ _ _ (ih _ _ hq.2)

def allow (s : S) (H : List (Trial I)) (i j : I) : Prop :=
  G.base ≤ G.u s i j ∧ ∃ q ∈ H, q.1 i = none ∧ G.score s q i ≤ G.u s i j

theorem upward {s : S} {H : List (Trial I)} {i j k : I}
    (h : G.allow s H i k) (v : G.u s i k < G.u s i j) : G.allow s H i j := by
  obtain ⟨h0,q,hq,hi,hv⟩ := h
  exact ⟨h0.trans v.le,q,hq,hi,hv.trans v.le⟩

variable {G} {s : S} {H : List (Trial I)} {r : Trial I}

theorem internal (h : G.Static s (G.allow s H) r.1) : G.exits s r.1 := by
  refine ⟨h.1, fun i k hi => (h.2.1 i k hi).1, ?_⟩
  intro i j e k l hi hj vi vj
  apply h.2.2 i j e (G.upward (h.2.1 i k hi) vi) (G.upward (h.2.1 j l hj) vj)
  · intro x hx
    rwa [Option.some.inj (hx.symm.trans hi)]
  · intro x hx
    rwa [Option.some.inj (hx.symm.trans hj)]

theorem obtain_support {D : S → Plan I → Prop}
    (past : ∀ q ∈ H, G.eligible D s q)
    (h : G.Static s (G.allow s H) r.1) (tail : D (G.next s r.1) r.2) :
    G.supported D s r := by
  intro i
  cases hi : r.1 i with
  | none => exact ⟨r,⟨internal h,tail⟩,hi,le_rfl⟩
  | some j =>
    obtain ⟨_,q,hq,hw,hle⟩ := h.2.1 i j hi
    exact ⟨q,past q hq,hw,by rwa [G.matched s r i j hi]⟩

theorem opens {n : Nat} (h : G.Static s (G.allow s H) r.1)
    (tail : G.Stable n (G.next s r.1) r.2) {i j : I}
    (v : G.score s r i < G.u s i j) : G.allow s (r :: H) i j := by
  cases hi : r.1 i with
  | none =>
    refine ⟨le_trans ?_ v.le,r,List.mem_cons_self,hi,v.le⟩
    unfold score
    rw [pay, hi]
    exact G.safe _ _ _ (G.individual n _ _ tail i)
  | some k =>
    rw [G.matched s r i k hi] at v
    obtain ⟨h0,q,hq,hw,hle⟩ := G.upward (h.2.1 i k hi) v
    exact ⟨h0,q,List.mem_cons_of_mem _ hq,hw,hle⟩

variable (G)

noncomputable def missing (s : S) (H : List (Trial I)) : Finset (I × I) := by
  classical
  exact (G.pairs s).filter (fun e => ¬(G.allow s H e.1 e.2 ∧ G.allow s H e.2 e.1))

theorem progress {n : Nat} (h : G.Static s (G.allow s H) r.1)
    (tail : G.Stable n (G.next s r.1) r.2) (bad : ¬G.clear s r) :
    (G.missing s (r :: H)).card < (G.missing s H).card := by
  classical
  have more : ∀ i j, G.allow s H i j → G.allow s (r :: H) i j := by
    rintro i j ⟨u,q,hq,hw,v⟩
    exact ⟨u,q,List.mem_cons_of_mem _ hq,hw,v⟩
  apply Finset.card_lt_card
  constructor
  · intro e he
    simp only [missing, Finset.mem_filter] at he ⊢
    exact ⟨he.1,fun hh => he.2 ⟨more _ _ hh.1,more _ _ hh.2⟩⟩
  · intro sub
    apply bad
    rintro ⟨i,j⟩ he hb
    have old : (i,j) ∈ G.missing s H := by
      simp only [missing, Finset.mem_filter]
      refine ⟨he,fun hh => h.2.2 i j he hh.1 hh.2 ?_ ?_⟩
      · intro k hk
        rw [← G.matched s r i k hk]
        exact hb.1
      · intro k hk
        rw [← G.matched s r j k hk]
        exact hb.2
    have z := sub old
    simp only [missing, Finset.mem_filter] at z
    exact z.2 ⟨opens h tail hb.1,opens h tail hb.2⟩

/-- A bounded repair trace; only failed trials enter the history. -/
inductive Run (n : Nat) (s : S) : List (Trial I) → Nat → Trial I → Prop
  | finish {H : List (Trial I)} {r : Trial I} (h : G.Static s (G.allow s H) r.1)
      (tail : G.Stable n (G.next s r.1) r.2) (done : G.clear s r) : Run n s H 1 r
  | retry {H : List (Trial I)} {r : Trial I} {t : Nat} {out : Trial I} (h : G.Static s (G.allow s H) r.1)
      (tail : G.Stable n (G.next s r.1) r.2) (bad : ¬G.clear s r)
      (rest : Run n s (r :: H) t out) : Run n s H (t+1) out

theorem sound {n t : Nat} (trace : G.Run n s H t r)
    (past : ∀ q ∈ H, G.eligible (G.Stable n) s q) :
    G.Stable (n+1) s (r.1 :: r.2) ∧ t ≤ (G.missing s H).card + 1 := by
  induction trace with
  | finish h tail done =>
    rw [Stable]
    exact ⟨⟨h.1,tail,obtain_support past h tail,done⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
  | retry h tail bad _ ih =>
    have result := ih (by
      intro q hq
      rcases List.mem_cons.mp hq with eq|mem
      · subst q; exact ⟨internal h,tail⟩
      · exact past q mem)
    exact ⟨result.1,Nat.succ_le_succ (result.2.trans (G.progress h tail bad))⟩

theorem run_exists (solve : G.Solver) {n : Nat} (child : ∀ s, ∃ p, G.Stable n s p)
    (s : S) (H : List (Trial I)) : ∃ t r, G.Run n s H t r := by
  obtain ⟨a,ha⟩ := solve s (G.allow s H)
  obtain ⟨p,hp⟩ := child (G.next s a)
  let x : Trial I := (a,p)
  by_cases done : G.clear s x
  · exact ⟨1,x,.finish ha hp done⟩
  · have dec := G.progress (r := x) ha hp done
    obtain ⟨t,r,hr⟩ := run_exists solve child s (x :: H)
    exact ⟨t+1,r,.retry (r := x) ha hp done hr⟩
termination_by (G.missing s H).card

theorem bounded (solve : G.Solver) {n : Nat} (child : ∀ s, ∃ p, G.Stable n s p)
    (s : S) : ∃ t r, G.Run n s [] t r ∧ G.Stable (n+1) s (r.1 :: r.2) ∧
      t ≤ (G.pairs s).card + 1 := by
  classical
  obtain ⟨t,r,hr⟩ := G.run_exists solve child s []
  obtain ⟨ok,ht⟩ := G.sound hr (by simp)
  exact ⟨t,r,hr,ok,ht.trans (Nat.succ_le_succ (Finset.card_le_card
    (by unfold missing; exact Finset.filter_subset _ _)))⟩

theorem all_horizons (solve : G.Solver) (n : Nat) (s : S) : ∃ p, G.Stable n s p := by
  induction n generalizing s with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨t,r,_,ok,_⟩ := G.bounded solve ih s
    exact ⟨_,ok⟩

/-- The exact search needs a floor test only for agents exiting today.
    A waiter can cite the plan itself even if it is not a repair output. -/
theorem exit_test (n : Nat) (s : S) (a : Now I) (p : Plan I) :
    G.Stable (n+1) s (a :: p) ↔
      G.feasible s a ∧ G.Stable n (G.next s a) p ∧ G.clear s (a,p) ∧
      ∀ i j, a i = some j → ∃ q, G.eligible (G.Stable n) s q ∧
        q.1 i = none ∧ G.score s q i ≤ G.u s i j := by
  rw [Stable]
  constructor
  · rintro ⟨hf,ht,hw,hc⟩
    refine ⟨hf,ht,hc,?_⟩
    intro i j hij
    rw [← G.matched s (a,p) i j hij]
    exact hw i
  · rintro ⟨hf,ht,hc,cert⟩
    have ex : G.exits s a := by
      refine ⟨hf,?_,?_⟩
      · intro i j hij
        obtain ⟨q,hq,hw,hle⟩ := cert i j hij
        apply le_trans _ hle
        unfold score
        rw [pay, hw]
        exact G.safe _ _ _ (G.individual n _ _ hq.2 i)
      · intro i j he k l hi hj vi vj
        apply hc (i,j) he
        exact ⟨(G.matched s (a,p) i k hi).trans_lt vi,
          (G.matched s (a,p) j l hj).trans_lt vj⟩
    refine ⟨hf,ht,?_,hc⟩
    intro i
    cases hi : a i with
    | none => exact ⟨(a,p),⟨ex,ht⟩,hi,le_rfl⟩
    | some j =>
      rw [G.matched s (a,p) i j hi]
      exact cert i j hi

#print axioms exit_test
#print axioms individual
#print axioms internal
#print axioms obtain_support
#print axioms opens
#print axioms progress
#print axioms sound
#print axioms run_exists
#print axioms bounded
#print axioms all_horizons
end Market
end Repair

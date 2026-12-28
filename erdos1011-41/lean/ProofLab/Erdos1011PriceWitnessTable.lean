import ProofLab.Erdos1011PricingLPSemantic

/- Numerical price witness table: exact range coverage and local checks.
   No optimality assumption and no trusted Python oracle. -/
structure Erdos1011PriceWitness where
  R : Nat
  J : Nat
  a : Nat
  b : Nat
  bound : Nat

def erdos1011PriceDomainRange (U : List Nat) (lo count : Nat) :
    List (Nat × Nat) :=
  (List.range count).flatMap fun i =>
    let R := lo + i
    (U.filter fun J => J &&& R == J).map fun J => (R,J)

def erdos1011PriceCheckWitnesses (U : List Nat) (limit : Nat → Nat)
    (bad : List (Nat × Nat)) (table : List Erdos1011PriceWitness) : Bool :=
  table.all fun w => decide
    (w.a < 11 ∧ w.b < 21 ∧ erdos1011Row U w.R w.J w.a w.b ≤ w.bound ∧
      (w.bound ≤ limit w.R ∨ (w.R,w.J) ∈ bad))

theorem erdos1011_price_witness_of_range
    {U : List Nat} {limit : Nat → Nat} {bad : List (Nat × Nat)}
    {table : List Erdos1011PriceWitness} {lo count R J : Nat}
    (hkeys : table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange U lo count)
    (hcheck : erdos1011PriceCheckWitnesses U limit bad table = true)
    (hR : lo ≤ R ∧ R < lo + count) (hJ : J ∈ U)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row U R J a b ≤ bound ∧
      (bound ≤ limit R ∨ (R,J) ∈ bad) := by
  have hm : (R,J) ∈ erdos1011PriceDomainRange U lo count := by
    unfold erdos1011PriceDomainRange
    apply List.mem_flatMap.mpr
    refine ⟨R - lo, List.mem_range.mpr (by omega),?_⟩
    rw [show lo + (R-lo) = R by omega]
    apply List.mem_map.mpr
    exact ⟨J,List.mem_filter.mpr ⟨hJ,by simp [hsub]⟩,rfl⟩
  rw [← hkeys] at hm
  obtain ⟨w,hw,heq⟩ := List.mem_map.mp hm
  have h := of_decide_eq_true (List.all_eq_true.mp hcheck w hw)
  have hR' : w.R = R := congrArg Prod.fst heq
  have hJ' : w.J = J := congrArg Prod.snd heq
  exact ⟨w.a,w.b,w.bound,by simpa only [hR',hJ'] using h⟩

#print axioms erdos1011_price_witness_of_range

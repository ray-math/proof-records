import ProofLab.Erdos1011PriceWitnessTable

/- Separate the finite key domain from full semantic row universe.
   This permits a fixed R with a large J domain to be partitioned. -/

theorem erdos1011_price_witness_of_domain_range
    {U domain : List Nat} {limit : Nat → Nat} {bad : List (Nat × Nat)}
    {table : List Erdos1011PriceWitness} {lo count R J : Nat}
    (hkeys : table.map (fun w => (w.R,w.J)) =
      erdos1011PriceDomainRange domain lo count)
    (hcheck : erdos1011PriceCheckWitnesses U limit bad table = true)
    (hR : lo ≤ R ∧ R < lo + count) (hJ : J ∈ domain)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row U R J a b ≤ bound ∧
      (bound ≤ limit R ∨ (R,J) ∈ bad) := by
  have hm : (R,J) ∈ erdos1011PriceDomainRange domain lo count := by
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


#print axioms erdos1011_price_witness_of_domain_range

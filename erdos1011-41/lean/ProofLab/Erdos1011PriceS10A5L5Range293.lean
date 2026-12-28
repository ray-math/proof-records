import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range293Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range293Table : List Erdos1011PriceWitness := [
  ⟨293, 1, 10, 8, 40⟩,
  ⟨293, 4, 10, 8, 40⟩,
  ⟨293, 5, 10, 10, 60⟩,
  ⟨293, 32, 10, 10, 40⟩,
  ⟨293, 33, 10, 10, 60⟩,
  ⟨293, 36, 10, 10, 60⟩,
  ⟨293, 37, 10, 10, 60⟩,
  ⟨293, 256, 10, 10, 40⟩,
  ⟨293, 257, 10, 10, 60⟩,
  ⟨293, 260, 10, 10, 60⟩,
  ⟨293, 261, 10, 10, 60⟩,
  ⟨293, 288, 8, 10, 56⟩,
  ⟨293, 289, 8, 10, 56⟩,
  ⟨293, 292, 8, 10, 56⟩,
  ⟨293, 293, 0, 10, 40⟩,
  ⟨294, 2, 10, 10, 40⟩,
  ⟨294, 4, 10, 10, 40⟩,
  ⟨294, 32, 10, 10, 40⟩,
  ⟨294, 34, 10, 10, 60⟩,
  ⟨294, 36, 10, 10, 60⟩,
  ⟨294, 256, 10, 10, 40⟩,
  ⟨294, 258, 10, 10, 60⟩,
  ⟨294, 260, 10, 10, 60⟩,
  ⟨294, 288, 8, 10, 60⟩,
  ⟨294, 290, 8, 10, 58⟩,
  ⟨294, 292, 8, 10, 58⟩,
  ⟨295, 1, 10, 8, 50⟩,
  ⟨295, 2, 10, 10, 50⟩,
  ⟨295, 4, 10, 8, 50⟩,
  ⟨295, 5, 8, 10, 80⟩,
  ⟨295, 32, 10, 10, 50⟩,
  ⟨295, 33, 8, 10, 78⟩,
  ⟨295, 34, 8, 10, 76⟩,
  ⟨295, 36, 8, 10, 78⟩,
  ⟨295, 37, 8, 10, 86⟩,
  ⟨295, 256, 10, 10, 50⟩,
  ⟨295, 257, 8, 10, 78⟩,
  ⟨295, 258, 8, 10, 76⟩,
  ⟨295, 260, 8, 10, 78⟩,
  ⟨295, 261, 8, 10, 86⟩,
  ⟨295, 288, 8, 10, 76⟩,
  ⟨295, 289, 8, 10, 84⟩,
  ⟨295, 290, 8, 10, 82⟩,
  ⟨295, 292, 8, 10, 84⟩,
  ⟨295, 293, 8, 10, 76⟩,
  ⟨296, 8, 10, 10, 30⟩,
  ⟨296, 32, 10, 10, 30⟩,
  ⟨296, 40, 10, 10, 40⟩,
  ⟨296, 256, 10, 10, 30⟩,
  ⟨296, 264, 10, 10, 40⟩,
  ⟨296, 288, 8, 10, 40⟩,
  ⟨296, 296, 0, 10, 30⟩,
  ⟨297, 1, 10, 8, 40⟩,
  ⟨297, 8, 10, 8, 40⟩,
  ⟨297, 9, 10, 10, 60⟩,
  ⟨297, 32, 10, 10, 40⟩,
  ⟨297, 33, 10, 10, 60⟩,
  ⟨297, 40, 10, 10, 60⟩,
  ⟨297, 41, 10, 10, 60⟩,
  ⟨297, 256, 10, 10, 40⟩,
  ⟨297, 257, 10, 10, 60⟩,
  ⟨297, 264, 10, 10, 60⟩,
  ⟨297, 265, 10, 10, 60⟩,
  ⟨297, 288, 8, 10, 56⟩,
  ⟨297, 289, 8, 10, 56⟩,
  ⟨297, 296, 8, 10, 56⟩,
  ⟨297, 297, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range293Keys : erdos1011PriceS10A5L5Range293Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range293Domain 293 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range293Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range293Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range293 {R J : Nat}
    (hR : 293 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range293Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range293Keys erdos1011PriceS10A5L5Range293Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range293

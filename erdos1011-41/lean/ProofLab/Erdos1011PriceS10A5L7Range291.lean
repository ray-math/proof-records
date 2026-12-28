import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range291Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range291Table : List Erdos1011PriceWitness := [
  ⟨291, 1, 10, 8, 40⟩,
  ⟨291, 2, 10, 10, 40⟩,
  ⟨291, 32, 10, 8, 38⟩,
  ⟨291, 33, 10, 10, 60⟩,
  ⟨291, 34, 10, 10, 60⟩,
  ⟨291, 256, 8, 10, 40⟩,
  ⟨291, 257, 8, 10, 56⟩,
  ⟨291, 258, 8, 10, 54⟩,
  ⟨291, 288, 8, 10, 58⟩,
  ⟨291, 289, 8, 10, 58⟩,
  ⟨291, 290, 8, 10, 56⟩,
  ⟨292, 4, 10, 10, 30⟩,
  ⟨292, 32, 10, 10, 30⟩,
  ⟨292, 36, 10, 10, 40⟩,
  ⟨292, 256, 10, 10, 30⟩,
  ⟨292, 260, 8, 10, 40⟩,
  ⟨292, 288, 8, 10, 40⟩,
  ⟨292, 292, 0, 10, 30⟩,
  ⟨293, 1, 10, 8, 38⟩,
  ⟨293, 4, 10, 8, 40⟩,
  ⟨293, 5, 10, 8, 60⟩,
  ⟨293, 32, 10, 8, 40⟩,
  ⟨293, 33, 10, 8, 60⟩,
  ⟨293, 36, 10, 8, 60⟩,
  ⟨293, 37, 10, 10, 60⟩,
  ⟨293, 256, 8, 10, 38⟩,
  ⟨293, 257, 8, 10, 56⟩,
  ⟨293, 260, 8, 10, 54⟩,
  ⟨293, 261, 8, 10, 56⟩,
  ⟨293, 288, 8, 10, 54⟩,
  ⟨293, 289, 8, 10, 56⟩,
  ⟨293, 292, 6, 10, 52⟩,
  ⟨293, 293, 0, 10, 40⟩,
  ⟨294, 2, 10, 10, 40⟩,
  ⟨294, 4, 10, 10, 40⟩,
  ⟨294, 32, 10, 8, 40⟩,
  ⟨294, 34, 10, 10, 60⟩,
  ⟨294, 36, 10, 10, 60⟩,
  ⟨294, 256, 10, 10, 40⟩,
  ⟨294, 258, 8, 10, 58⟩,
  ⟨294, 260, 8, 10, 58⟩,
  ⟨294, 288, 8, 10, 60⟩,
  ⟨294, 290, 8, 10, 58⟩,
  ⟨294, 292, 8, 10, 58⟩,
  ⟨295, 1, 10, 8, 48⟩,
  ⟨295, 2, 8, 10, 48⟩,
  ⟨295, 4, 8, 8, 50⟩,
  ⟨295, 5, 8, 8, 76⟩,
  ⟨295, 32, 10, 6, 48⟩,
  ⟨295, 33, 8, 8, 76⟩,
  ⟨295, 34, 8, 10, 74⟩,
  ⟨295, 36, 8, 8, 74⟩,
  ⟨295, 37, 8, 10, 86⟩,
  ⟨295, 256, 8, 10, 48⟩,
  ⟨295, 257, 8, 10, 74⟩,
  ⟨295, 258, 8, 10, 70⟩,
  ⟨295, 260, 8, 10, 72⟩,
  ⟨295, 261, 8, 10, 82⟩,
  ⟨295, 288, 8, 10, 74⟩,
  ⟨295, 289, 8, 10, 84⟩,
  ⟨295, 290, 8, 10, 80⟩,
  ⟨295, 292, 8, 10, 82⟩,
  ⟨295, 293, 8, 10, 76⟩,
  ⟨296, 8, 10, 8, 30⟩,
  ⟨296, 32, 10, 8, 30⟩,
  ⟨296, 40, 10, 10, 40⟩,
  ⟨296, 256, 8, 10, 30⟩,
  ⟨296, 264, 8, 10, 38⟩,
  ⟨296, 288, 8, 10, 38⟩,
  ⟨296, 296, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range291Keys : erdos1011PriceS10A5L7Range291Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range291Domain 291 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range291Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range291Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range291 {R J : Nat}
    (hR : 291 ≤ R ∧ R < 297) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range291Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range291Keys erdos1011PriceS10A5L7Range291Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range291

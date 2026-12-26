import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range333Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range333Table : List Erdos1011PriceWitness := [
  ⟨333, 1, 8, 4, 38⟩,
  ⟨333, 4, 8, 6, 40⟩,
  ⟨333, 5, 8, 6, 64⟩,
  ⟨333, 8, 8, 6, 40⟩,
  ⟨333, 9, 8, 6, 64⟩,
  ⟨333, 64, 8, 8, 40⟩,
  ⟨333, 65, 6, 8, 64⟩,
  ⟨333, 68, 6, 8, 62⟩,
  ⟨333, 69, 6, 8, 70⟩,
  ⟨333, 72, 6, 8, 62⟩,
  ⟨333, 73, 6, 8, 70⟩,
  ⟨333, 256, 8, 8, 40⟩,
  ⟨333, 257, 6, 8, 64⟩,
  ⟨333, 260, 6, 8, 62⟩,
  ⟨333, 261, 6, 8, 70⟩,
  ⟨333, 264, 6, 8, 62⟩,
  ⟨333, 265, 6, 8, 70⟩,
  ⟨333, 320, 6, 8, 56⟩,
  ⟨333, 321, 6, 8, 64⟩,
  ⟨333, 324, 4, 8, 60⟩,
  ⟨333, 325, 4, 8, 58⟩,
  ⟨333, 328, 4, 8, 60⟩,
  ⟨333, 329, 4, 8, 58⟩,
  ⟨334, 2, 8, 6, 40⟩,
  ⟨334, 4, 8, 8, 40⟩,
  ⟨334, 8, 8, 6, 40⟩,
  ⟨334, 10, 6, 8, 64⟩,
  ⟨334, 64, 8, 8, 40⟩,
  ⟨334, 66, 6, 8, 62⟩,
  ⟨334, 68, 6, 8, 60⟩,
  ⟨334, 72, 6, 8, 62⟩,
  ⟨334, 74, 6, 8, 68⟩,
  ⟨334, 256, 8, 8, 40⟩,
  ⟨334, 258, 6, 8, 62⟩,
  ⟨334, 260, 6, 8, 60⟩,
  ⟨334, 264, 6, 8, 62⟩,
  ⟨334, 266, 6, 8, 68⟩,
  ⟨334, 320, 6, 8, 60⟩,
  ⟨334, 322, 6, 8, 66⟩,
  ⟨334, 324, 6, 8, 64⟩,
  ⟨334, 328, 6, 8, 66⟩,
  ⟨334, 330, 6, 8, 60⟩,
  ⟨335, 1, 6, 4, 44⟩,
  ⟨335, 2, 6, 6, 44⟩,
  ⟨335, 4, 6, 6, 44⟩,
  ⟨335, 5, 6, 6, 70⟩,
  ⟨335, 8, 6, 4, 44⟩,
  ⟨335, 9, 6, 6, 70⟩,
  ⟨335, 10, 6, 6, 70⟩,
  ⟨335, 64, 6, 6, 44⟩,
  ⟨335, 65, 6, 6, 70⟩,
  ⟨335, 66, 6, 8, 68⟩,
  ⟨335, 68, 6, 8, 68⟩,
  ⟨335, 69, 4, 8, 82⟩,
  ⟨335, 72, 6, 6, 70⟩,
  ⟨335, 73, 6, 8, 84⟩,
  ⟨335, 74, 4, 8, 82⟩,
  ⟨335, 256, 6, 6, 44⟩,
  ⟨335, 257, 6, 6, 70⟩,
  ⟨335, 258, 6, 8, 68⟩,
  ⟨335, 260, 6, 8, 68⟩,
  ⟨335, 261, 4, 8, 82⟩,
  ⟨335, 264, 6, 6, 70⟩,
  ⟨335, 265, 6, 8, 84⟩,
  ⟨335, 266, 4, 8, 82⟩,
  ⟨335, 320, 6, 8, 68⟩,
  ⟨335, 321, 4, 8, 82⟩,
  ⟨335, 322, 4, 8, 74⟩,
  ⟨335, 324, 4, 8, 74⟩,
  ⟨335, 325, 4, 8, 76⟩,
  ⟨335, 328, 4, 8, 82⟩,
  ⟨335, 329, 4, 8, 84⟩,
  ⟨335, 330, 4, 8, 76⟩,
  ⟨336, 16, 8, 8, 24⟩,
  ⟨336, 64, 8, 8, 24⟩,
  ⟨336, 80, 8, 8, 32⟩,
  ⟨336, 256, 8, 8, 24⟩,
  ⟨336, 272, 8, 8, 32⟩,
  ⟨336, 320, 6, 8, 32⟩,
  ⟨336, 336, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L5Range333Keys : erdos1011PriceS9A4L5Range333Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range333Domain 333 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range333Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range333Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range333 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 337) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range333Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range333Keys erdos1011PriceS9A4L5Range333Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range333

import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range334Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range334Table : List Erdos1011PriceWitness := [
  ⟨334, 2, 6, 6, 36⟩,
  ⟨334, 4, 6, 8, 34⟩,
  ⟨334, 8, 6, 6, 36⟩,
  ⟨334, 10, 6, 6, 56⟩,
  ⟨334, 64, 6, 4, 36⟩,
  ⟨334, 66, 6, 6, 54⟩,
  ⟨334, 68, 4, 8, 54⟩,
  ⟨334, 72, 6, 6, 54⟩,
  ⟨334, 74, 6, 6, 62⟩,
  ⟨334, 256, 6, 4, 34⟩,
  ⟨334, 258, 6, 6, 54⟩,
  ⟨334, 260, 6, 6, 54⟩,
  ⟨334, 264, 6, 6, 54⟩,
  ⟨334, 266, 6, 6, 64⟩,
  ⟨334, 320, 6, 4, 54⟩,
  ⟨334, 322, 6, 6, 62⟩,
  ⟨334, 324, 4, 8, 62⟩,
  ⟨334, 328, 6, 6, 60⟩,
  ⟨334, 330, 6, 8, 60⟩,
  ⟨335, 1, 4, 6, 36⟩,
  ⟨335, 2, 4, 6, 36⟩,
  ⟨335, 4, 4, 6, 36⟩,
  ⟨335, 5, 4, 6, 54⟩,
  ⟨335, 8, 6, 4, 36⟩,
  ⟨335, 9, 4, 6, 54⟩,
  ⟨335, 10, 4, 6, 54⟩,
  ⟨335, 64, 6, 2, 34⟩,
  ⟨335, 65, 4, 6, 54⟩,
  ⟨335, 66, 4, 6, 54⟩,
  ⟨335, 68, 4, 6, 54⟩,
  ⟨335, 69, 4, 6, 66⟩,
  ⟨335, 72, 4, 4, 54⟩,
  ⟨335, 73, 4, 6, 64⟩,
  ⟨335, 74, 4, 6, 64⟩,
  ⟨335, 256, 6, 4, 34⟩,
  ⟨335, 258, 4, 6, 54⟩,
  ⟨335, 260, 4, 6, 54⟩,
  ⟨335, 264, 4, 4, 56⟩,
  ⟨335, 266, 4, 6, 66⟩,
  ⟨335, 320, 4, 4, 56⟩,
  ⟨335, 322, 4, 6, 66⟩,
  ⟨335, 324, 4, 6, 66⟩,
  ⟨335, 328, 4, 6, 66⟩,
  ⟨335, 330, 4, 6, 72⟩,
  ⟨336, 16, 6, 6, 22⟩,
  ⟨336, 64, 6, 6, 22⟩,
  ⟨336, 80, 6, 6, 30⟩,
  ⟨336, 256, 6, 6, 22⟩,
  ⟨336, 272, 6, 6, 28⟩,
  ⟨336, 320, 6, 6, 30⟩,
  ⟨336, 336, 0, 8, 24⟩,
  ⟨337, 1, 6, 8, 28⟩,
  ⟨337, 16, 6, 6, 30⟩,
  ⟨337, 17, 6, 8, 42⟩,
  ⟨337, 64, 6, 4, 30⟩,
  ⟨337, 65, 6, 6, 42⟩,
  ⟨337, 80, 6, 6, 42⟩,
  ⟨337, 81, 6, 8, 44⟩,
  ⟨337, 256, 6, 6, 30⟩,
  ⟨337, 272, 6, 6, 42⟩,
  ⟨337, 320, 6, 6, 44⟩,
  ⟨337, 336, 6, 8, 46⟩,
  ⟨338, 2, 6, 6, 28⟩,
  ⟨338, 16, 6, 6, 28⟩,
  ⟨338, 18, 4, 6, 40⟩,
  ⟨338, 64, 6, 6, 28⟩,
  ⟨338, 66, 6, 6, 40⟩,
  ⟨338, 80, 6, 6, 42⟩,
  ⟨338, 82, 4, 6, 40⟩,
  ⟨338, 256, 6, 6, 28⟩,
  ⟨338, 258, 6, 6, 42⟩,
  ⟨338, 272, 6, 6, 40⟩,
  ⟨338, 274, 4, 6, 40⟩,
  ⟨338, 320, 6, 6, 40⟩,
  ⟨338, 322, 6, 6, 44⟩,
  ⟨338, 336, 6, 6, 44⟩,
  ⟨338, 338, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L9Range334Keys : erdos1011PriceS9A4L9Range334Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range334Domain 334 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range334Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range334Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range334 {R J : Nat}
    (hR : 334 ≤ R ∧ R < 339) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range334Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range334Keys erdos1011PriceS9A4L9Range334Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range334

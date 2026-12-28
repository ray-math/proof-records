import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range334Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range334Table : List Erdos1011PriceWitness := [
  ⟨334, 2, 8, 8, 46⟩,
  ⟨334, 4, 8, 10, 44⟩,
  ⟨334, 8, 8, 8, 46⟩,
  ⟨334, 10, 8, 8, 72⟩,
  ⟨334, 64, 8, 6, 46⟩,
  ⟨334, 66, 8, 8, 70⟩,
  ⟨334, 68, 8, 10, 70⟩,
  ⟨334, 72, 8, 8, 70⟩,
  ⟨334, 74, 8, 8, 80⟩,
  ⟨334, 256, 8, 6, 44⟩,
  ⟨334, 258, 8, 8, 70⟩,
  ⟨334, 260, 8, 8, 70⟩,
  ⟨334, 264, 8, 8, 70⟩,
  ⟨334, 266, 8, 8, 82⟩,
  ⟨334, 320, 8, 6, 70⟩,
  ⟨334, 322, 8, 8, 80⟩,
  ⟨334, 324, 8, 10, 80⟩,
  ⟨334, 328, 8, 8, 78⟩,
  ⟨334, 330, 8, 10, 76⟩,
  ⟨335, 1, 6, 8, 48⟩,
  ⟨335, 2, 6, 8, 48⟩,
  ⟨335, 4, 6, 8, 48⟩,
  ⟨335, 5, 6, 8, 74⟩,
  ⟨335, 8, 8, 6, 48⟩,
  ⟨335, 9, 6, 8, 74⟩,
  ⟨335, 10, 6, 8, 74⟩,
  ⟨335, 64, 8, 4, 46⟩,
  ⟨335, 65, 6, 8, 74⟩,
  ⟨335, 66, 6, 8, 74⟩,
  ⟨335, 68, 6, 8, 74⟩,
  ⟨335, 69, 6, 8, 90⟩,
  ⟨335, 72, 6, 6, 74⟩,
  ⟨335, 73, 6, 8, 88⟩,
  ⟨335, 74, 6, 8, 88⟩,
  ⟨335, 256, 8, 6, 46⟩,
  ⟨335, 258, 6, 8, 74⟩,
  ⟨335, 260, 6, 8, 74⟩,
  ⟨335, 264, 6, 6, 76⟩,
  ⟨335, 266, 6, 8, 90⟩,
  ⟨335, 320, 6, 6, 76⟩,
  ⟨335, 322, 6, 8, 90⟩,
  ⟨335, 324, 6, 8, 90⟩,
  ⟨335, 328, 6, 8, 90⟩,
  ⟨335, 330, 6, 8, 96⟩,
  ⟨336, 16, 8, 8, 28⟩,
  ⟨336, 64, 8, 8, 28⟩,
  ⟨336, 80, 8, 8, 38⟩,
  ⟨336, 256, 8, 8, 28⟩,
  ⟨336, 272, 8, 8, 36⟩,
  ⟨336, 320, 8, 8, 38⟩,
  ⟨336, 336, 0, 10, 30⟩,
  ⟨337, 1, 8, 10, 36⟩,
  ⟨337, 16, 8, 8, 38⟩,
  ⟨337, 17, 8, 10, 54⟩,
  ⟨337, 64, 8, 6, 38⟩,
  ⟨337, 65, 8, 8, 54⟩,
  ⟨337, 80, 8, 8, 54⟩,
  ⟨337, 81, 8, 10, 56⟩,
  ⟨337, 256, 8, 8, 38⟩,
  ⟨337, 272, 8, 8, 54⟩,
  ⟨337, 320, 8, 8, 56⟩,
  ⟨337, 336, 8, 10, 58⟩,
  ⟨338, 2, 8, 8, 36⟩,
  ⟨338, 16, 8, 8, 36⟩,
  ⟨338, 18, 6, 8, 52⟩,
  ⟨338, 64, 8, 8, 36⟩,
  ⟨338, 66, 8, 8, 52⟩,
  ⟨338, 80, 8, 8, 54⟩,
  ⟨338, 82, 6, 8, 52⟩,
  ⟨338, 256, 8, 8, 36⟩,
  ⟨338, 258, 8, 8, 54⟩,
  ⟨338, 272, 8, 8, 52⟩,
  ⟨338, 274, 6, 8, 52⟩,
  ⟨338, 320, 8, 8, 52⟩,
  ⟨338, 322, 8, 8, 56⟩,
  ⟨338, 336, 8, 8, 56⟩,
  ⟨338, 338, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range334Keys : erdos1011PriceS10A5L9Range334Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range334Domain 334 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range334Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range334Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range334 {R J : Nat}
    (hR : 334 ≤ R ∧ R < 339) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range334Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range334Keys erdos1011PriceS10A5L9Range334Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range334

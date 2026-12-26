import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range397Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 6, 4, 32⟩,
  ⟨397, 4, 6, 4, 32⟩,
  ⟨397, 5, 6, 6, 52⟩,
  ⟨397, 8, 6, 6, 32⟩,
  ⟨397, 9, 6, 6, 50⟩,
  ⟨397, 128, 6, 6, 32⟩,
  ⟨397, 129, 6, 6, 50⟩,
  ⟨397, 132, 6, 6, 50⟩,
  ⟨397, 133, 6, 6, 62⟩,
  ⟨397, 136, 6, 6, 52⟩,
  ⟨397, 137, 4, 6, 60⟩,
  ⟨397, 256, 6, 6, 32⟩,
  ⟨397, 260, 4, 6, 50⟩,
  ⟨397, 264, 4, 8, 48⟩,
  ⟨398, 2, 6, 4, 32⟩,
  ⟨398, 4, 6, 6, 32⟩,
  ⟨398, 8, 6, 6, 32⟩,
  ⟨398, 10, 6, 6, 50⟩,
  ⟨398, 128, 6, 6, 32⟩,
  ⟨398, 130, 6, 6, 50⟩,
  ⟨398, 132, 4, 8, 48⟩,
  ⟨398, 136, 6, 6, 52⟩,
  ⟨398, 138, 4, 6, 60⟩,
  ⟨398, 256, 6, 4, 32⟩,
  ⟨398, 258, 6, 6, 52⟩,
  ⟨398, 260, 4, 6, 50⟩,
  ⟨398, 264, 6, 6, 50⟩,
  ⟨398, 266, 6, 6, 62⟩,
  ⟨399, 1, 4, 4, 32⟩,
  ⟨399, 2, 4, 4, 32⟩,
  ⟨399, 4, 4, 4, 32⟩,
  ⟨399, 5, 4, 6, 50⟩,
  ⟨399, 8, 4, 4, 32⟩,
  ⟨399, 9, 4, 6, 50⟩,
  ⟨399, 10, 4, 6, 50⟩,
  ⟨399, 128, 4, 4, 32⟩,
  ⟨399, 129, 4, 6, 50⟩,
  ⟨399, 130, 4, 6, 50⟩,
  ⟨399, 132, 4, 6, 50⟩,
  ⟨399, 133, 4, 6, 64⟩,
  ⟨399, 136, 4, 4, 50⟩,
  ⟨399, 137, 4, 6, 62⟩,
  ⟨399, 138, 4, 6, 62⟩,
  ⟨399, 256, 4, 4, 32⟩,
  ⟨399, 258, 4, 6, 50⟩,
  ⟨399, 260, 4, 6, 50⟩,
  ⟨399, 264, 4, 6, 50⟩,
  ⟨399, 266, 4, 6, 64⟩,
  ⟨400, 16, 8, 6, 24⟩,
  ⟨400, 128, 8, 8, 24⟩,
  ⟨400, 144, 6, 8, 32⟩,
  ⟨400, 256, 8, 8, 24⟩,
  ⟨400, 272, 8, 8, 32⟩,
  ⟨401, 1, 6, 6, 30⟩,
  ⟨401, 16, 6, 6, 30⟩,
  ⟨401, 17, 6, 6, 44⟩,
  ⟨401, 128, 6, 6, 30⟩,
  ⟨401, 129, 6, 8, 44⟩,
  ⟨401, 144, 6, 6, 42⟩,
  ⟨401, 145, 6, 8, 46⟩,
  ⟨401, 256, 6, 8, 28⟩,
  ⟨401, 272, 6, 8, 42⟩,
  ⟨402, 2, 6, 6, 30⟩,
  ⟨402, 16, 6, 6, 30⟩,
  ⟨402, 18, 6, 6, 42⟩,
  ⟨402, 128, 6, 8, 28⟩,
  ⟨402, 130, 6, 8, 42⟩,
  ⟨402, 144, 6, 8, 40⟩,
  ⟨402, 146, 6, 8, 42⟩,
  ⟨402, 256, 6, 6, 30⟩,
  ⟨402, 258, 6, 6, 46⟩,
  ⟨402, 272, 6, 6, 44⟩,
  ⟨402, 274, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range397Keys : erdos1011PriceS9A4L9Range397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range397Domain 397 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range397Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 403) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range397Keys erdos1011PriceS9A4L9Range397Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range397

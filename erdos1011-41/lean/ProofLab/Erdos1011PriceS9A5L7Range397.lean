import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range397Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 6, 4, 32⟩,
  ⟨397, 4, 6, 4, 34⟩,
  ⟨397, 5, 6, 6, 52⟩,
  ⟨397, 8, 6, 6, 34⟩,
  ⟨397, 9, 6, 6, 52⟩,
  ⟨397, 128, 6, 6, 34⟩,
  ⟨397, 129, 6, 6, 52⟩,
  ⟨397, 132, 6, 6, 54⟩,
  ⟨397, 133, 6, 8, 62⟩,
  ⟨397, 136, 4, 8, 54⟩,
  ⟨397, 137, 4, 8, 62⟩,
  ⟨397, 256, 6, 6, 34⟩,
  ⟨397, 257, 6, 6, 52⟩,
  ⟨397, 260, 6, 6, 54⟩,
  ⟨397, 261, 6, 8, 62⟩,
  ⟨397, 264, 4, 8, 54⟩,
  ⟨397, 265, 4, 8, 62⟩,
  ⟨397, 384, 4, 8, 48⟩,
  ⟨397, 385, 4, 8, 56⟩,
  ⟨397, 388, 4, 8, 56⟩,
  ⟨397, 389, 4, 8, 60⟩,
  ⟨397, 392, 3, 8, 56⟩,
  ⟨397, 393, 2, 8, 58⟩,
  ⟨398, 2, 6, 4, 30⟩,
  ⟨398, 4, 6, 6, 30⟩,
  ⟨398, 8, 6, 4, 30⟩,
  ⟨398, 10, 6, 6, 48⟩,
  ⟨398, 128, 6, 6, 30⟩,
  ⟨398, 130, 6, 6, 50⟩,
  ⟨398, 132, 4, 8, 50⟩,
  ⟨398, 136, 6, 6, 50⟩,
  ⟨398, 138, 4, 8, 60⟩,
  ⟨398, 256, 6, 6, 30⟩,
  ⟨398, 258, 6, 6, 50⟩,
  ⟨398, 260, 4, 8, 50⟩,
  ⟨398, 264, 6, 6, 50⟩,
  ⟨398, 266, 4, 8, 60⟩,
  ⟨398, 384, 4, 8, 50⟩,
  ⟨398, 386, 4, 8, 58⟩,
  ⟨398, 388, 4, 8, 58⟩,
  ⟨398, 392, 4, 8, 58⟩,
  ⟨398, 394, 4, 8, 62⟩,
  ⟨399, 1, 4, 4, 32⟩,
  ⟨399, 2, 4, 4, 32⟩,
  ⟨399, 4, 4, 4, 32⟩,
  ⟨399, 5, 4, 6, 50⟩,
  ⟨399, 8, 4, 4, 32⟩,
  ⟨399, 9, 4, 4, 50⟩,
  ⟨399, 10, 4, 6, 50⟩,
  ⟨399, 128, 4, 4, 32⟩,
  ⟨399, 129, 4, 6, 50⟩,
  ⟨399, 130, 4, 6, 50⟩,
  ⟨399, 132, 4, 6, 50⟩,
  ⟨399, 133, 4, 6, 64⟩,
  ⟨399, 136, 4, 6, 50⟩,
  ⟨399, 137, 4, 6, 62⟩,
  ⟨399, 138, 4, 6, 64⟩,
  ⟨399, 256, 4, 4, 32⟩,
  ⟨399, 257, 4, 6, 50⟩,
  ⟨399, 258, 4, 6, 50⟩,
  ⟨399, 260, 4, 6, 50⟩,
  ⟨399, 261, 4, 6, 64⟩,
  ⟨399, 264, 4, 6, 50⟩,
  ⟨399, 265, 4, 6, 62⟩,
  ⟨399, 266, 4, 6, 64⟩,
  ⟨399, 384, 4, 6, 50⟩,
  ⟨399, 385, 4, 6, 64⟩,
  ⟨399, 386, 3, 8, 63⟩,
  ⟨399, 388, 3, 8, 63⟩,
  ⟨399, 389, 3, 8, 70⟩,
  ⟨399, 392, 4, 6, 64⟩,
  ⟨399, 393, 2, 8, 70⟩,
  ⟨399, 394, 3, 8, 70⟩,
  ⟨400, 16, 8, 6, 22⟩,
  ⟨400, 128, 8, 8, 24⟩,
  ⟨400, 144, 8, 8, 32⟩,
  ⟨400, 256, 8, 8, 24⟩,
  ⟨400, 272, 8, 8, 32⟩,
  ⟨400, 384, 6, 10, 32⟩,
  ⟨400, 400, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range397Keys : erdos1011PriceS9A5L7Range397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range397Domain 397 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range397Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 401) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range397Keys erdos1011PriceS9A5L7Range397Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range397

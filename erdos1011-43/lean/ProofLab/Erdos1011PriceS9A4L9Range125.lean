import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range125Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range125Table : List Erdos1011PriceWitness := [
  ⟨125, 1, 6, 2, 34⟩,
  ⟨125, 4, 6, 4, 34⟩,
  ⟨125, 5, 4, 4, 56⟩,
  ⟨125, 8, 4, 6, 36⟩,
  ⟨125, 9, 4, 6, 54⟩,
  ⟨125, 16, 4, 6, 36⟩,
  ⟨125, 17, 4, 6, 54⟩,
  ⟨125, 20, 4, 6, 54⟩,
  ⟨125, 21, 4, 6, 66⟩,
  ⟨125, 32, 4, 6, 36⟩,
  ⟨125, 33, 4, 6, 54⟩,
  ⟨125, 36, 4, 6, 54⟩,
  ⟨125, 37, 4, 6, 66⟩,
  ⟨125, 40, 4, 6, 54⟩,
  ⟨125, 41, 4, 6, 66⟩,
  ⟨125, 64, 6, 4, 36⟩,
  ⟨125, 65, 4, 4, 54⟩,
  ⟨125, 68, 4, 4, 56⟩,
  ⟨125, 69, 4, 6, 66⟩,
  ⟨125, 72, 4, 6, 54⟩,
  ⟨125, 73, 4, 6, 64⟩,
  ⟨125, 80, 4, 6, 54⟩,
  ⟨125, 81, 4, 6, 64⟩,
  ⟨125, 84, 4, 6, 66⟩,
  ⟨125, 85, 4, 6, 72⟩,
  ⟨126, 2, 4, 4, 32⟩,
  ⟨126, 4, 4, 4, 32⟩,
  ⟨126, 8, 4, 4, 32⟩,
  ⟨126, 10, 4, 6, 50⟩,
  ⟨126, 16, 4, 4, 32⟩,
  ⟨126, 18, 4, 6, 50⟩,
  ⟨126, 20, 4, 6, 50⟩,
  ⟨126, 32, 4, 4, 32⟩,
  ⟨126, 34, 4, 6, 50⟩,
  ⟨126, 36, 4, 6, 50⟩,
  ⟨126, 40, 4, 6, 50⟩,
  ⟨126, 42, 4, 6, 64⟩,
  ⟨126, 64, 4, 4, 32⟩,
  ⟨126, 66, 4, 4, 50⟩,
  ⟨126, 68, 4, 6, 50⟩,
  ⟨126, 72, 4, 6, 50⟩,
  ⟨126, 74, 4, 6, 62⟩,
  ⟨126, 80, 4, 6, 50⟩,
  ⟨126, 82, 4, 6, 62⟩,
  ⟨126, 84, 4, 6, 64⟩,
  ⟨127, 1, 4, 2, 28⟩,
  ⟨127, 2, 4, 4, 28⟩,
  ⟨127, 4, 4, 4, 28⟩,
  ⟨127, 5, 3, 5, 50⟩,
  ⟨127, 8, 4, 4, 28⟩,
  ⟨127, 9, 3, 4, 50⟩,
  ⟨127, 10, 3, 5, 50⟩,
  ⟨127, 16, 4, 4, 28⟩,
  ⟨127, 17, 3, 4, 50⟩,
  ⟨127, 18, 3, 5, 50⟩,
  ⟨127, 20, 3, 5, 50⟩,
  ⟨127, 21, 3, 6, 63⟩,
  ⟨127, 32, 4, 4, 28⟩,
  ⟨127, 33, 3, 5, 50⟩,
  ⟨127, 34, 3, 5, 50⟩,
  ⟨127, 36, 3, 5, 50⟩,
  ⟨127, 37, 3, 6, 63⟩,
  ⟨127, 40, 3, 5, 50⟩,
  ⟨127, 41, 3, 6, 63⟩,
  ⟨127, 42, 3, 6, 64⟩,
  ⟨127, 64, 4, 2, 28⟩,
  ⟨127, 65, 3, 4, 48⟩,
  ⟨127, 66, 3, 5, 50⟩,
  ⟨127, 68, 3, 4, 50⟩,
  ⟨127, 69, 3, 5, 62⟩,
  ⟨127, 72, 3, 4, 50⟩,
  ⟨127, 73, 3, 5, 62⟩,
  ⟨127, 74, 3, 6, 63⟩,
  ⟨127, 80, 3, 5, 50⟩,
  ⟨127, 81, 3, 5, 62⟩,
  ⟨127, 82, 3, 6, 63⟩,
  ⟨127, 84, 3, 6, 63⟩,
  ⟨127, 85, 3, 6, 72⟩,
  ⟨128, 128, 0, 8, 8⟩]

theorem erdos1011PriceS9A4L9Range125Keys : erdos1011PriceS9A4L9Range125Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range125Domain 125 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range125Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range125Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range125 {R J : Nat}
    (hR : 125 ≤ R ∧ R < 129) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range125Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range125Keys erdos1011PriceS9A4L9Range125Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range125

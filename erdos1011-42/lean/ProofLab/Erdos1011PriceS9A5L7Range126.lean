import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range126Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range126Table : List Erdos1011PriceWitness := [
  ⟨126, 2, 6, 4, 44⟩,
  ⟨126, 4, 6, 6, 44⟩,
  ⟨126, 8, 6, 6, 44⟩,
  ⟨126, 10, 6, 6, 70⟩,
  ⟨126, 16, 6, 6, 44⟩,
  ⟨126, 18, 6, 6, 70⟩,
  ⟨126, 20, 6, 8, 70⟩,
  ⟨126, 32, 6, 6, 44⟩,
  ⟨126, 34, 6, 6, 70⟩,
  ⟨126, 36, 6, 8, 70⟩,
  ⟨126, 40, 6, 8, 70⟩,
  ⟨126, 42, 5, 8, 86⟩,
  ⟨126, 64, 6, 4, 44⟩,
  ⟨126, 66, 6, 6, 70⟩,
  ⟨126, 68, 6, 6, 70⟩,
  ⟨126, 72, 6, 6, 70⟩,
  ⟨126, 74, 6, 8, 86⟩,
  ⟨126, 80, 6, 6, 70⟩,
  ⟨126, 82, 6, 8, 86⟩,
  ⟨126, 84, 5, 8, 86⟩,
  ⟨127, 1, 4, 4, 42⟩,
  ⟨127, 2, 4, 4, 42⟩,
  ⟨127, 4, 4, 4, 42⟩,
  ⟨127, 5, 4, 6, 64⟩,
  ⟨127, 8, 4, 4, 42⟩,
  ⟨127, 9, 4, 6, 64⟩,
  ⟨127, 10, 4, 6, 64⟩,
  ⟨127, 16, 4, 4, 42⟩,
  ⟨127, 17, 4, 6, 64⟩,
  ⟨127, 18, 4, 6, 64⟩,
  ⟨127, 20, 4, 6, 64⟩,
  ⟨127, 21, 4, 8, 82⟩,
  ⟨127, 32, 4, 4, 42⟩,
  ⟨127, 33, 4, 6, 64⟩,
  ⟨127, 34, 4, 6, 64⟩,
  ⟨127, 36, 4, 6, 64⟩,
  ⟨127, 37, 4, 8, 82⟩,
  ⟨127, 40, 4, 6, 64⟩,
  ⟨127, 41, 4, 8, 82⟩,
  ⟨127, 42, 4, 8, 82⟩,
  ⟨127, 64, 4, 4, 42⟩,
  ⟨127, 66, 4, 6, 64⟩,
  ⟨127, 68, 4, 6, 64⟩,
  ⟨127, 72, 4, 6, 64⟩,
  ⟨127, 74, 4, 8, 82⟩,
  ⟨127, 80, 4, 6, 64⟩,
  ⟨127, 82, 4, 8, 82⟩,
  ⟨127, 84, 4, 8, 82⟩,
  ⟨128, 128, 0, 10, 10⟩,
  ⟨129, 1, 10, 8, 18⟩,
  ⟨129, 128, 8, 10, 18⟩,
  ⟨129, 129, 0, 10, 20⟩,
  ⟨130, 2, 10, 8, 18⟩,
  ⟨130, 128, 8, 10, 18⟩,
  ⟨130, 130, 0, 10, 20⟩,
  ⟨131, 1, 8, 8, 26⟩,
  ⟨131, 2, 8, 8, 26⟩,
  ⟨131, 128, 8, 8, 26⟩,
  ⟨131, 129, 8, 10, 36⟩,
  ⟨131, 130, 8, 10, 36⟩,
  ⟨132, 4, 10, 8, 18⟩,
  ⟨132, 128, 8, 10, 18⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 10, 6, 28⟩,
  ⟨133, 4, 10, 6, 28⟩,
  ⟨133, 5, 10, 8, 36⟩,
  ⟨133, 128, 6, 10, 26⟩,
  ⟨133, 129, 6, 10, 34⟩,
  ⟨133, 132, 6, 10, 34⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 8, 8, 26⟩,
  ⟨134, 4, 8, 8, 26⟩,
  ⟨134, 128, 8, 8, 26⟩,
  ⟨134, 130, 8, 10, 36⟩,
  ⟨134, 132, 8, 10, 36⟩]

theorem erdos1011PriceS9A5L7Range126Keys : erdos1011PriceS9A5L7Range126Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range126Domain 126 9 := by decide +kernel

theorem erdos1011PriceS9A5L7Range126Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range126Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range126 {R J : Nat}
    (hR : 126 ≤ R ∧ R < 135) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range126Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range126Keys erdos1011PriceS9A5L7Range126Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range126

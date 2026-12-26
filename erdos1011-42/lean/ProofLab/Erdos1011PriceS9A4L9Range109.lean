import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range109Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 6, 4, 32⟩,
  ⟨109, 4, 6, 6, 32⟩,
  ⟨109, 5, 6, 6, 52⟩,
  ⟨109, 8, 6, 6, 32⟩,
  ⟨109, 9, 6, 6, 50⟩,
  ⟨109, 32, 6, 6, 32⟩,
  ⟨109, 33, 6, 6, 50⟩,
  ⟨109, 36, 6, 6, 50⟩,
  ⟨109, 37, 4, 6, 60⟩,
  ⟨109, 40, 6, 6, 54⟩,
  ⟨109, 41, 4, 6, 62⟩,
  ⟨109, 64, 6, 6, 32⟩,
  ⟨109, 65, 4, 6, 50⟩,
  ⟨109, 68, 4, 6, 50⟩,
  ⟨109, 69, 4, 8, 56⟩,
  ⟨109, 72, 4, 6, 50⟩,
  ⟨109, 73, 4, 6, 54⟩,
  ⟨110, 2, 6, 6, 32⟩,
  ⟨110, 4, 6, 6, 32⟩,
  ⟨110, 8, 6, 4, 32⟩,
  ⟨110, 10, 6, 6, 50⟩,
  ⟨110, 32, 6, 4, 32⟩,
  ⟨110, 34, 6, 6, 50⟩,
  ⟨110, 36, 4, 6, 50⟩,
  ⟨110, 40, 6, 6, 52⟩,
  ⟨110, 42, 6, 6, 62⟩,
  ⟨110, 64, 6, 6, 32⟩,
  ⟨110, 66, 6, 6, 52⟩,
  ⟨110, 68, 4, 8, 48⟩,
  ⟨110, 72, 6, 6, 50⟩,
  ⟨110, 74, 4, 6, 60⟩,
  ⟨111, 1, 4, 4, 36⟩,
  ⟨111, 2, 4, 6, 34⟩,
  ⟨111, 4, 4, 6, 34⟩,
  ⟨111, 5, 4, 6, 52⟩,
  ⟨111, 8, 6, 4, 34⟩,
  ⟨111, 9, 4, 4, 54⟩,
  ⟨111, 10, 4, 6, 52⟩,
  ⟨111, 32, 6, 4, 34⟩,
  ⟨111, 33, 4, 4, 54⟩,
  ⟨111, 34, 4, 6, 52⟩,
  ⟨111, 36, 4, 6, 52⟩,
  ⟨111, 37, 4, 6, 64⟩,
  ⟨111, 40, 4, 4, 56⟩,
  ⟨111, 41, 4, 6, 66⟩,
  ⟨111, 42, 4, 6, 66⟩,
  ⟨111, 64, 4, 4, 36⟩,
  ⟨111, 65, 4, 6, 52⟩,
  ⟨111, 66, 4, 6, 52⟩,
  ⟨111, 68, 4, 6, 52⟩,
  ⟨111, 69, 3, 6, 64⟩,
  ⟨111, 72, 4, 4, 54⟩,
  ⟨111, 73, 4, 6, 62⟩,
  ⟨111, 74, 4, 6, 64⟩,
  ⟨112, 16, 8, 6, 24⟩,
  ⟨112, 32, 6, 8, 24⟩,
  ⟨112, 64, 8, 6, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨113, 1, 6, 6, 30⟩,
  ⟨113, 16, 6, 6, 30⟩,
  ⟨113, 17, 6, 6, 44⟩,
  ⟨113, 32, 6, 8, 28⟩,
  ⟨113, 33, 6, 8, 42⟩,
  ⟨113, 64, 6, 6, 30⟩,
  ⟨113, 65, 6, 6, 42⟩,
  ⟨113, 80, 6, 8, 44⟩,
  ⟨113, 81, 6, 8, 46⟩,
  ⟨114, 2, 6, 6, 30⟩,
  ⟨114, 16, 6, 6, 30⟩,
  ⟨114, 18, 6, 6, 42⟩,
  ⟨114, 32, 6, 8, 28⟩,
  ⟨114, 34, 6, 8, 42⟩,
  ⟨114, 64, 6, 6, 30⟩,
  ⟨114, 66, 6, 6, 44⟩,
  ⟨114, 80, 6, 8, 44⟩,
  ⟨114, 82, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range109Keys : erdos1011PriceS9A4L9Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range109Domain 109 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range109Keys erdos1011PriceS9A4L9Range109Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range109

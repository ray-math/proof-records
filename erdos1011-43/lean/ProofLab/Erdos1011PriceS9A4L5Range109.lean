import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range109Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 8, 4, 38⟩,
  ⟨109, 4, 8, 6, 40⟩,
  ⟨109, 5, 8, 6, 64⟩,
  ⟨109, 8, 8, 6, 40⟩,
  ⟨109, 9, 8, 6, 64⟩,
  ⟨109, 32, 8, 8, 40⟩,
  ⟨109, 33, 6, 8, 64⟩,
  ⟨109, 36, 6, 8, 62⟩,
  ⟨109, 37, 6, 8, 70⟩,
  ⟨109, 40, 6, 8, 62⟩,
  ⟨109, 41, 6, 8, 70⟩,
  ⟨109, 64, 8, 8, 40⟩,
  ⟨109, 65, 6, 8, 64⟩,
  ⟨109, 68, 6, 8, 62⟩,
  ⟨109, 69, 6, 8, 70⟩,
  ⟨109, 72, 6, 8, 62⟩,
  ⟨109, 73, 6, 8, 70⟩,
  ⟨109, 96, 6, 8, 56⟩,
  ⟨109, 97, 6, 8, 64⟩,
  ⟨109, 100, 4, 8, 60⟩,
  ⟨109, 101, 4, 8, 58⟩,
  ⟨109, 104, 4, 8, 60⟩,
  ⟨109, 105, 4, 8, 58⟩,
  ⟨110, 2, 8, 6, 40⟩,
  ⟨110, 4, 8, 8, 40⟩,
  ⟨110, 8, 8, 6, 40⟩,
  ⟨110, 10, 6, 8, 64⟩,
  ⟨110, 32, 8, 8, 40⟩,
  ⟨110, 34, 6, 8, 62⟩,
  ⟨110, 36, 6, 8, 60⟩,
  ⟨110, 40, 6, 8, 62⟩,
  ⟨110, 42, 6, 8, 68⟩,
  ⟨110, 64, 8, 8, 40⟩,
  ⟨110, 66, 6, 8, 62⟩,
  ⟨110, 68, 6, 8, 60⟩,
  ⟨110, 72, 6, 8, 62⟩,
  ⟨110, 74, 6, 8, 68⟩,
  ⟨110, 96, 6, 8, 60⟩,
  ⟨110, 98, 6, 8, 66⟩,
  ⟨110, 100, 6, 8, 64⟩,
  ⟨110, 104, 6, 8, 66⟩,
  ⟨110, 106, 6, 8, 60⟩,
  ⟨111, 1, 6, 4, 44⟩,
  ⟨111, 2, 6, 6, 44⟩,
  ⟨111, 4, 6, 6, 44⟩,
  ⟨111, 5, 6, 6, 70⟩,
  ⟨111, 8, 6, 4, 44⟩,
  ⟨111, 9, 6, 6, 70⟩,
  ⟨111, 10, 6, 6, 70⟩,
  ⟨111, 32, 6, 6, 44⟩,
  ⟨111, 33, 6, 6, 70⟩,
  ⟨111, 34, 6, 8, 68⟩,
  ⟨111, 36, 6, 8, 68⟩,
  ⟨111, 37, 4, 8, 82⟩,
  ⟨111, 40, 6, 6, 70⟩,
  ⟨111, 41, 6, 8, 84⟩,
  ⟨111, 42, 4, 8, 82⟩,
  ⟨111, 64, 6, 6, 44⟩,
  ⟨111, 65, 6, 6, 70⟩,
  ⟨111, 66, 6, 8, 68⟩,
  ⟨111, 68, 6, 8, 68⟩,
  ⟨111, 69, 4, 8, 82⟩,
  ⟨111, 72, 6, 6, 70⟩,
  ⟨111, 73, 6, 8, 84⟩,
  ⟨111, 74, 4, 8, 82⟩,
  ⟨111, 96, 6, 8, 68⟩,
  ⟨111, 97, 4, 8, 82⟩,
  ⟨111, 98, 4, 8, 74⟩,
  ⟨111, 100, 4, 8, 74⟩,
  ⟨111, 101, 4, 8, 76⟩,
  ⟨111, 104, 4, 8, 82⟩,
  ⟨111, 105, 4, 8, 84⟩,
  ⟨111, 106, 4, 8, 76⟩,
  ⟨112, 16, 8, 8, 24⟩,
  ⟨112, 32, 8, 8, 24⟩,
  ⟨112, 48, 8, 8, 32⟩,
  ⟨112, 64, 8, 8, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨112, 96, 6, 8, 32⟩,
  ⟨112, 112, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L5Range109Keys : erdos1011PriceS9A4L5Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range109Domain 109 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range109Keys erdos1011PriceS9A4L5Range109Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range109

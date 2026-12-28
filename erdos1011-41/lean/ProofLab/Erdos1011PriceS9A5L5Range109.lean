import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range109Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 8, 4, 42⟩,
  ⟨109, 4, 8, 6, 44⟩,
  ⟨109, 5, 8, 6, 68⟩,
  ⟨109, 8, 8, 6, 44⟩,
  ⟨109, 9, 8, 6, 68⟩,
  ⟨109, 32, 8, 8, 44⟩,
  ⟨109, 33, 8, 8, 68⟩,
  ⟨109, 36, 6, 8, 70⟩,
  ⟨109, 37, 6, 8, 80⟩,
  ⟨109, 40, 6, 8, 70⟩,
  ⟨109, 41, 6, 8, 80⟩,
  ⟨109, 64, 8, 8, 44⟩,
  ⟨109, 65, 8, 8, 68⟩,
  ⟨109, 68, 6, 8, 70⟩,
  ⟨109, 69, 6, 8, 80⟩,
  ⟨109, 72, 6, 8, 70⟩,
  ⟨109, 73, 6, 8, 80⟩,
  ⟨109, 96, 6, 10, 60⟩,
  ⟨109, 97, 6, 10, 70⟩,
  ⟨109, 100, 4, 10, 66⟩,
  ⟨109, 101, 4, 10, 66⟩,
  ⟨109, 104, 4, 10, 66⟩,
  ⟨109, 105, 4, 10, 66⟩,
  ⟨110, 2, 8, 6, 40⟩,
  ⟨110, 4, 8, 8, 40⟩,
  ⟨110, 8, 8, 6, 40⟩,
  ⟨110, 10, 6, 8, 64⟩,
  ⟨110, 32, 8, 8, 40⟩,
  ⟨110, 34, 6, 8, 64⟩,
  ⟨110, 36, 6, 8, 64⟩,
  ⟨110, 40, 6, 8, 64⟩,
  ⟨110, 42, 6, 8, 74⟩,
  ⟨110, 64, 8, 8, 40⟩,
  ⟨110, 66, 6, 8, 64⟩,
  ⟨110, 68, 6, 8, 64⟩,
  ⟨110, 72, 6, 8, 64⟩,
  ⟨110, 74, 6, 8, 74⟩,
  ⟨110, 96, 6, 8, 64⟩,
  ⟨110, 98, 6, 10, 72⟩,
  ⟨110, 100, 6, 10, 70⟩,
  ⟨110, 104, 6, 10, 72⟩,
  ⟨110, 106, 6, 10, 68⟩,
  ⟨111, 1, 6, 4, 44⟩,
  ⟨111, 2, 6, 6, 44⟩,
  ⟨111, 4, 6, 6, 44⟩,
  ⟨111, 5, 6, 6, 70⟩,
  ⟨111, 8, 6, 4, 44⟩,
  ⟨111, 9, 6, 6, 70⟩,
  ⟨111, 10, 6, 6, 70⟩,
  ⟨111, 32, 6, 6, 44⟩,
  ⟨111, 33, 6, 6, 70⟩,
  ⟨111, 34, 6, 8, 70⟩,
  ⟨111, 36, 6, 8, 70⟩,
  ⟨111, 37, 5, 8, 86⟩,
  ⟨111, 40, 6, 6, 70⟩,
  ⟨111, 41, 6, 8, 86⟩,
  ⟨111, 42, 5, 8, 86⟩,
  ⟨111, 64, 6, 6, 44⟩,
  ⟨111, 65, 6, 6, 70⟩,
  ⟨111, 66, 6, 8, 70⟩,
  ⟨111, 68, 6, 8, 70⟩,
  ⟨111, 69, 5, 8, 86⟩,
  ⟨111, 72, 6, 6, 70⟩,
  ⟨111, 73, 6, 8, 86⟩,
  ⟨111, 74, 5, 8, 86⟩,
  ⟨111, 96, 6, 8, 70⟩,
  ⟨111, 97, 4, 8, 86⟩,
  ⟨111, 98, 4, 10, 80⟩,
  ⟨111, 100, 4, 10, 80⟩,
  ⟨111, 101, 4, 10, 84⟩,
  ⟨111, 104, 4, 8, 86⟩,
  ⟨111, 105, 4, 10, 92⟩,
  ⟨111, 106, 4, 10, 84⟩,
  ⟨112, 16, 10, 8, 28⟩,
  ⟨112, 32, 10, 10, 30⟩,
  ⟨112, 48, 10, 10, 40⟩,
  ⟨112, 64, 10, 10, 30⟩,
  ⟨112, 80, 10, 10, 40⟩,
  ⟨112, 96, 6, 10, 36⟩,
  ⟨112, 112, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L5Range109Keys : erdos1011PriceS9A5L5Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range109Domain 109 4 := by decide +kernel

theorem erdos1011PriceS9A5L5Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range109Keys erdos1011PriceS9A5L5Range109Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range109

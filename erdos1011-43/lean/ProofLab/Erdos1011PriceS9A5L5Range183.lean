import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range183Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 6, 6, 44⟩,
  ⟨183, 2, 6, 6, 44⟩,
  ⟨183, 4, 6, 4, 44⟩,
  ⟨183, 5, 6, 6, 70⟩,
  ⟨183, 16, 6, 4, 44⟩,
  ⟨183, 18, 6, 6, 70⟩,
  ⟨183, 20, 6, 6, 70⟩,
  ⟨183, 32, 6, 6, 44⟩,
  ⟨183, 33, 6, 8, 70⟩,
  ⟨183, 34, 6, 8, 70⟩,
  ⟨183, 36, 6, 6, 70⟩,
  ⟨183, 37, 5, 8, 86⟩,
  ⟨183, 48, 6, 6, 70⟩,
  ⟨183, 50, 5, 8, 86⟩,
  ⟨183, 52, 6, 8, 86⟩,
  ⟨183, 128, 6, 6, 44⟩,
  ⟨183, 129, 6, 8, 70⟩,
  ⟨183, 130, 6, 8, 70⟩,
  ⟨183, 132, 6, 6, 70⟩,
  ⟨183, 133, 5, 8, 86⟩,
  ⟨183, 144, 6, 6, 70⟩,
  ⟨183, 146, 5, 8, 86⟩,
  ⟨183, 148, 6, 8, 86⟩,
  ⟨183, 160, 6, 8, 70⟩,
  ⟨183, 161, 4, 10, 80⟩,
  ⟨183, 162, 4, 10, 80⟩,
  ⟨183, 164, 4, 8, 86⟩,
  ⟨183, 165, 4, 10, 84⟩,
  ⟨183, 176, 4, 8, 86⟩,
  ⟨183, 178, 4, 10, 84⟩,
  ⟨183, 180, 4, 10, 92⟩,
  ⟨184, 8, 8, 8, 36⟩,
  ⟨184, 16, 8, 8, 36⟩,
  ⟨184, 32, 8, 8, 36⟩,
  ⟨184, 40, 8, 10, 54⟩,
  ⟨184, 48, 8, 10, 54⟩,
  ⟨184, 128, 8, 8, 36⟩,
  ⟨184, 136, 8, 10, 54⟩,
  ⟨184, 144, 8, 10, 54⟩,
  ⟨184, 160, 6, 10, 52⟩,
  ⟨184, 168, 6, 10, 52⟩,
  ⟨184, 176, 6, 10, 52⟩,
  ⟨185, 1, 8, 6, 40⟩,
  ⟨185, 8, 8, 6, 40⟩,
  ⟨185, 9, 6, 8, 64⟩,
  ⟨185, 16, 8, 8, 40⟩,
  ⟨185, 32, 8, 8, 40⟩,
  ⟨185, 33, 6, 8, 64⟩,
  ⟨185, 40, 6, 8, 64⟩,
  ⟨185, 41, 6, 8, 74⟩,
  ⟨185, 48, 6, 8, 64⟩,
  ⟨185, 128, 8, 8, 40⟩,
  ⟨185, 129, 6, 8, 64⟩,
  ⟨185, 136, 6, 8, 64⟩,
  ⟨185, 137, 6, 8, 74⟩,
  ⟨185, 144, 6, 8, 64⟩,
  ⟨185, 160, 6, 8, 64⟩,
  ⟨185, 161, 6, 10, 72⟩,
  ⟨185, 168, 6, 10, 72⟩,
  ⟨185, 169, 6, 10, 68⟩,
  ⟨185, 176, 6, 10, 70⟩]

theorem erdos1011PriceS9A5L5Range183Keys : erdos1011PriceS9A5L5Range183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range183Domain 183 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range183Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range183Keys erdos1011PriceS9A5L5Range183Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range183

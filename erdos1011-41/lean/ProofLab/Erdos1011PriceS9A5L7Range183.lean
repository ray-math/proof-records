import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range183Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 6, 4, 40⟩,
  ⟨183, 2, 6, 6, 40⟩,
  ⟨183, 4, 6, 4, 40⟩,
  ⟨183, 5, 6, 6, 64⟩,
  ⟨183, 16, 6, 4, 40⟩,
  ⟨183, 17, 6, 6, 64⟩,
  ⟨183, 18, 4, 6, 64⟩,
  ⟨183, 20, 6, 6, 66⟩,
  ⟨183, 21, 5, 6, 80⟩,
  ⟨183, 32, 6, 4, 40⟩,
  ⟨183, 33, 6, 6, 66⟩,
  ⟨183, 34, 4, 6, 64⟩,
  ⟨183, 36, 6, 6, 64⟩,
  ⟨183, 37, 5, 6, 80⟩,
  ⟨183, 128, 6, 6, 40⟩,
  ⟨183, 129, 4, 6, 64⟩,
  ⟨183, 130, 4, 8, 58⟩,
  ⟨183, 132, 4, 6, 64⟩,
  ⟨183, 133, 4, 8, 74⟩,
  ⟨183, 144, 4, 6, 64⟩,
  ⟨183, 145, 4, 8, 74⟩,
  ⟨183, 146, 4, 8, 70⟩,
  ⟨183, 148, 4, 8, 76⟩,
  ⟨183, 149, 4, 8, 80⟩,
  ⟨183, 160, 4, 6, 64⟩,
  ⟨183, 161, 4, 8, 76⟩,
  ⟨183, 162, 4, 8, 70⟩,
  ⟨183, 164, 4, 8, 74⟩,
  ⟨183, 165, 4, 8, 80⟩,
  ⟨184, 8, 8, 6, 32⟩,
  ⟨184, 16, 8, 8, 32⟩,
  ⟨184, 32, 8, 6, 32⟩,
  ⟨184, 40, 8, 8, 48⟩,
  ⟨184, 128, 8, 8, 32⟩,
  ⟨184, 136, 6, 8, 50⟩,
  ⟨184, 144, 6, 10, 48⟩,
  ⟨184, 160, 6, 8, 50⟩,
  ⟨184, 168, 6, 10, 54⟩,
  ⟨185, 1, 8, 4, 38⟩,
  ⟨185, 8, 6, 6, 40⟩,
  ⟨185, 9, 6, 6, 58⟩,
  ⟨185, 16, 6, 8, 38⟩,
  ⟨185, 17, 6, 8, 58⟩,
  ⟨185, 32, 8, 6, 38⟩,
  ⟨185, 33, 6, 6, 60⟩,
  ⟨185, 40, 6, 6, 60⟩,
  ⟨185, 41, 6, 8, 68⟩,
  ⟨185, 128, 6, 8, 38⟩,
  ⟨185, 129, 6, 8, 58⟩,
  ⟨185, 136, 6, 8, 58⟩,
  ⟨185, 137, 6, 8, 66⟩,
  ⟨185, 144, 6, 8, 58⟩,
  ⟨185, 145, 4, 8, 68⟩,
  ⟨185, 160, 6, 8, 58⟩,
  ⟨185, 161, 6, 8, 68⟩,
  ⟨185, 168, 6, 8, 68⟩,
  ⟨185, 169, 6, 8, 68⟩,
  ⟨186, 2, 8, 4, 38⟩,
  ⟨186, 8, 8, 6, 38⟩,
  ⟨186, 10, 6, 6, 60⟩,
  ⟨186, 16, 6, 8, 38⟩,
  ⟨186, 18, 6, 8, 58⟩,
  ⟨186, 32, 6, 6, 40⟩,
  ⟨186, 34, 6, 6, 58⟩,
  ⟨186, 40, 6, 6, 60⟩,
  ⟨186, 42, 6, 8, 68⟩,
  ⟨186, 128, 6, 8, 38⟩,
  ⟨186, 130, 6, 8, 58⟩,
  ⟨186, 136, 6, 8, 58⟩,
  ⟨186, 138, 6, 8, 68⟩,
  ⟨186, 144, 6, 8, 58⟩,
  ⟨186, 146, 4, 8, 68⟩,
  ⟨186, 160, 6, 8, 58⟩,
  ⟨186, 162, 6, 8, 66⟩,
  ⟨186, 168, 6, 8, 68⟩,
  ⟨186, 170, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range183Keys : erdos1011PriceS9A5L7Range183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range183Domain 183 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range183Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range183Keys erdos1011PriceS9A5L7Range183Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range183

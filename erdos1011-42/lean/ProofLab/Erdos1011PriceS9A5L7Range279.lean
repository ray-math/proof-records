import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range279Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 6, 6, 40⟩,
  ⟨279, 2, 6, 8, 38⟩,
  ⟨279, 4, 8, 6, 38⟩,
  ⟨279, 5, 6, 6, 60⟩,
  ⟨279, 16, 8, 4, 38⟩,
  ⟨279, 17, 6, 6, 58⟩,
  ⟨279, 18, 6, 8, 58⟩,
  ⟨279, 20, 6, 6, 60⟩,
  ⟨279, 21, 6, 8, 68⟩,
  ⟨279, 256, 6, 8, 38⟩,
  ⟨279, 257, 6, 8, 58⟩,
  ⟨279, 258, 6, 8, 58⟩,
  ⟨279, 260, 6, 8, 58⟩,
  ⟨279, 261, 6, 8, 68⟩,
  ⟨279, 272, 6, 8, 58⟩,
  ⟨279, 273, 6, 8, 66⟩,
  ⟨279, 274, 4, 8, 68⟩,
  ⟨279, 276, 6, 8, 68⟩,
  ⟨279, 277, 6, 8, 68⟩,
  ⟨280, 8, 8, 8, 26⟩,
  ⟨280, 16, 8, 8, 26⟩,
  ⟨280, 256, 8, 8, 26⟩,
  ⟨280, 264, 8, 10, 36⟩,
  ⟨280, 272, 8, 10, 36⟩,
  ⟨281, 1, 8, 6, 32⟩,
  ⟨281, 8, 8, 8, 32⟩,
  ⟨281, 9, 8, 8, 48⟩,
  ⟨281, 16, 8, 8, 32⟩,
  ⟨281, 17, 8, 8, 48⟩,
  ⟨281, 256, 8, 8, 32⟩,
  ⟨281, 257, 6, 8, 50⟩,
  ⟨281, 264, 6, 8, 50⟩,
  ⟨281, 265, 6, 10, 52⟩,
  ⟨281, 272, 6, 8, 50⟩,
  ⟨281, 273, 6, 10, 52⟩,
  ⟨282, 2, 8, 6, 32⟩,
  ⟨282, 8, 8, 6, 34⟩,
  ⟨282, 10, 8, 8, 50⟩,
  ⟨282, 16, 8, 8, 34⟩,
  ⟨282, 18, 8, 8, 50⟩,
  ⟨282, 256, 6, 8, 34⟩,
  ⟨282, 258, 6, 8, 48⟩,
  ⟨282, 264, 6, 8, 48⟩,
  ⟨282, 266, 6, 10, 52⟩,
  ⟨282, 272, 6, 10, 46⟩,
  ⟨282, 274, 6, 10, 50⟩,
  ⟨283, 1, 6, 6, 38⟩,
  ⟨283, 2, 6, 6, 38⟩,
  ⟨283, 8, 6, 6, 38⟩,
  ⟨283, 9, 6, 6, 58⟩,
  ⟨283, 10, 6, 6, 60⟩,
  ⟨283, 16, 6, 6, 38⟩,
  ⟨283, 17, 6, 8, 56⟩,
  ⟨283, 18, 6, 6, 58⟩,
  ⟨283, 256, 6, 8, 36⟩,
  ⟨283, 257, 6, 8, 56⟩,
  ⟨283, 258, 6, 8, 56⟩,
  ⟨283, 264, 6, 8, 56⟩,
  ⟨283, 265, 4, 8, 66⟩,
  ⟨283, 266, 6, 8, 68⟩,
  ⟨283, 272, 6, 8, 56⟩,
  ⟨283, 273, 4, 8, 62⟩,
  ⟨283, 274, 4, 8, 66⟩,
  ⟨284, 4, 8, 6, 32⟩,
  ⟨284, 8, 8, 8, 32⟩,
  ⟨284, 16, 8, 6, 32⟩,
  ⟨284, 20, 8, 8, 48⟩,
  ⟨284, 256, 8, 8, 32⟩,
  ⟨284, 260, 6, 8, 50⟩,
  ⟨284, 264, 6, 10, 48⟩,
  ⟨284, 272, 6, 8, 50⟩,
  ⟨284, 276, 6, 10, 54⟩]

theorem erdos1011PriceS9A5L7Range279Keys : erdos1011PriceS9A5L7Range279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range279Domain 279 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range279Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 285) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range279Keys erdos1011PriceS9A5L7Range279Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range279

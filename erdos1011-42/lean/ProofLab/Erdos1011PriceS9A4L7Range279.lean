import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range279Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range279Table : List Erdos1011PriceWitness := [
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
  ⟨279, 257, 6, 8, 56⟩,
  ⟨279, 258, 6, 8, 54⟩,
  ⟨279, 260, 6, 8, 58⟩,
  ⟨279, 261, 6, 8, 64⟩,
  ⟨279, 272, 6, 8, 58⟩,
  ⟨279, 273, 6, 8, 64⟩,
  ⟨279, 274, 4, 8, 62⟩,
  ⟨279, 276, 6, 8, 66⟩,
  ⟨279, 277, 6, 8, 60⟩,
  ⟨280, 8, 8, 8, 24⟩,
  ⟨280, 16, 8, 8, 24⟩,
  ⟨280, 256, 8, 8, 24⟩,
  ⟨280, 264, 8, 8, 32⟩,
  ⟨280, 272, 8, 8, 32⟩,
  ⟨281, 1, 8, 6, 32⟩,
  ⟨281, 8, 8, 8, 32⟩,
  ⟨281, 9, 8, 8, 48⟩,
  ⟨281, 16, 8, 8, 32⟩,
  ⟨281, 17, 8, 8, 48⟩,
  ⟨281, 256, 8, 8, 32⟩,
  ⟨281, 257, 6, 8, 48⟩,
  ⟨281, 264, 6, 8, 46⟩,
  ⟨281, 265, 6, 8, 46⟩,
  ⟨281, 272, 6, 8, 46⟩,
  ⟨281, 273, 6, 8, 46⟩,
  ⟨282, 2, 8, 6, 30⟩,
  ⟨282, 8, 8, 6, 32⟩,
  ⟨282, 10, 8, 8, 48⟩,
  ⟨282, 16, 8, 8, 32⟩,
  ⟨282, 18, 8, 8, 48⟩,
  ⟨282, 256, 6, 8, 32⟩,
  ⟨282, 258, 6, 8, 46⟩,
  ⟨282, 264, 6, 8, 44⟩,
  ⟨282, 266, 6, 8, 46⟩,
  ⟨282, 272, 6, 8, 42⟩,
  ⟨282, 274, 6, 8, 44⟩,
  ⟨283, 1, 6, 6, 38⟩,
  ⟨283, 2, 6, 6, 38⟩,
  ⟨283, 8, 6, 6, 38⟩,
  ⟨283, 9, 6, 6, 58⟩,
  ⟨283, 10, 6, 6, 60⟩,
  ⟨283, 16, 6, 6, 38⟩,
  ⟨283, 17, 6, 8, 56⟩,
  ⟨283, 18, 6, 6, 58⟩,
  ⟨283, 256, 6, 8, 36⟩,
  ⟨283, 257, 6, 8, 54⟩,
  ⟨283, 258, 6, 8, 56⟩,
  ⟨283, 264, 6, 8, 56⟩,
  ⟨283, 265, 4, 8, 62⟩,
  ⟨283, 266, 6, 8, 64⟩,
  ⟨283, 272, 6, 8, 54⟩,
  ⟨283, 273, 4, 8, 56⟩,
  ⟨283, 274, 4, 8, 62⟩,
  ⟨284, 4, 8, 6, 32⟩,
  ⟨284, 8, 8, 8, 32⟩,
  ⟨284, 16, 8, 6, 32⟩,
  ⟨284, 20, 8, 8, 48⟩,
  ⟨284, 256, 8, 8, 32⟩,
  ⟨284, 260, 6, 8, 48⟩,
  ⟨284, 264, 6, 8, 44⟩,
  ⟨284, 272, 6, 8, 48⟩,
  ⟨284, 276, 6, 8, 48⟩]

theorem erdos1011PriceS9A4L7Range279Keys : erdos1011PriceS9A4L7Range279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range279Domain 279 6 := by decide +kernel

theorem erdos1011PriceS9A4L7Range279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range279Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 285) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range279Keys erdos1011PriceS9A4L7Range279Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range279

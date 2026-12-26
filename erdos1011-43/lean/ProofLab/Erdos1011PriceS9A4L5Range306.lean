import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range306Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range306Table : List Erdos1011PriceWitness := [
  ⟨306, 2, 8, 6, 32⟩,
  ⟨306, 16, 8, 6, 32⟩,
  ⟨306, 18, 8, 8, 48⟩,
  ⟨306, 32, 8, 8, 32⟩,
  ⟨306, 34, 8, 8, 48⟩,
  ⟨306, 48, 8, 8, 48⟩,
  ⟨306, 50, 8, 8, 48⟩,
  ⟨306, 256, 8, 8, 32⟩,
  ⟨306, 258, 8, 8, 48⟩,
  ⟨306, 272, 8, 8, 48⟩,
  ⟨306, 274, 8, 8, 48⟩,
  ⟨306, 288, 6, 8, 44⟩,
  ⟨306, 290, 6, 8, 44⟩,
  ⟨306, 304, 6, 8, 44⟩,
  ⟨306, 306, 0, 8, 32⟩,
  ⟨307, 1, 8, 8, 40⟩,
  ⟨307, 2, 8, 6, 40⟩,
  ⟨307, 16, 8, 6, 40⟩,
  ⟨307, 18, 6, 8, 64⟩,
  ⟨307, 32, 8, 8, 40⟩,
  ⟨307, 33, 6, 8, 60⟩,
  ⟨307, 34, 6, 8, 62⟩,
  ⟨307, 48, 6, 8, 62⟩,
  ⟨307, 50, 6, 8, 68⟩,
  ⟨307, 256, 8, 8, 40⟩,
  ⟨307, 257, 6, 8, 60⟩,
  ⟨307, 258, 6, 8, 62⟩,
  ⟨307, 272, 6, 8, 62⟩,
  ⟨307, 274, 6, 8, 68⟩,
  ⟨307, 288, 6, 8, 60⟩,
  ⟨307, 289, 6, 8, 64⟩,
  ⟨307, 290, 6, 8, 66⟩,
  ⟨307, 304, 6, 8, 66⟩,
  ⟨307, 306, 6, 8, 60⟩,
  ⟨308, 4, 8, 6, 32⟩,
  ⟨308, 16, 8, 6, 32⟩,
  ⟨308, 20, 8, 8, 48⟩,
  ⟨308, 32, 8, 8, 32⟩,
  ⟨308, 36, 8, 8, 48⟩,
  ⟨308, 48, 8, 8, 48⟩,
  ⟨308, 52, 8, 8, 48⟩,
  ⟨308, 256, 8, 8, 32⟩,
  ⟨308, 260, 8, 8, 48⟩,
  ⟨308, 272, 8, 8, 48⟩,
  ⟨308, 276, 8, 8, 48⟩,
  ⟨308, 288, 6, 8, 44⟩,
  ⟨308, 292, 6, 8, 44⟩,
  ⟨308, 304, 6, 8, 44⟩,
  ⟨308, 308, 0, 8, 32⟩,
  ⟨309, 1, 8, 6, 40⟩,
  ⟨309, 4, 8, 4, 38⟩,
  ⟨309, 5, 8, 6, 64⟩,
  ⟨309, 16, 8, 6, 40⟩,
  ⟨309, 20, 8, 6, 64⟩,
  ⟨309, 32, 8, 8, 40⟩,
  ⟨309, 33, 6, 8, 62⟩,
  ⟨309, 36, 6, 8, 64⟩,
  ⟨309, 37, 6, 8, 70⟩,
  ⟨309, 48, 6, 8, 62⟩,
  ⟨309, 52, 6, 8, 70⟩,
  ⟨309, 256, 8, 8, 40⟩,
  ⟨309, 257, 6, 8, 62⟩,
  ⟨309, 260, 6, 8, 64⟩,
  ⟨309, 261, 6, 8, 70⟩,
  ⟨309, 272, 6, 8, 62⟩,
  ⟨309, 276, 6, 8, 70⟩,
  ⟨309, 288, 6, 8, 56⟩,
  ⟨309, 289, 4, 8, 60⟩,
  ⟨309, 292, 6, 8, 64⟩,
  ⟨309, 293, 4, 8, 58⟩,
  ⟨309, 304, 4, 8, 60⟩,
  ⟨309, 308, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L5Range306Keys : erdos1011PriceS9A4L5Range306Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range306Domain 306 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range306Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range306Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range306 {R J : Nat}
    (hR : 306 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range306Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range306Keys erdos1011PriceS9A4L5Range306Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range306

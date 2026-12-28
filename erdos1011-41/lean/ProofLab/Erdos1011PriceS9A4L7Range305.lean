import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range305Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range305Table : List Erdos1011PriceWitness := [
  ⟨305, 1, 8, 6, 30⟩,
  ⟨305, 16, 8, 8, 32⟩,
  ⟨305, 17, 8, 8, 48⟩,
  ⟨305, 32, 8, 6, 32⟩,
  ⟨305, 33, 8, 8, 48⟩,
  ⟨305, 256, 6, 8, 32⟩,
  ⟨305, 257, 6, 8, 46⟩,
  ⟨305, 272, 6, 8, 42⟩,
  ⟨305, 273, 6, 8, 44⟩,
  ⟨305, 288, 6, 8, 44⟩,
  ⟨305, 289, 6, 8, 46⟩,
  ⟨306, 2, 8, 6, 32⟩,
  ⟨306, 16, 8, 8, 32⟩,
  ⟨306, 18, 8, 8, 48⟩,
  ⟨306, 32, 8, 8, 32⟩,
  ⟨306, 34, 8, 8, 48⟩,
  ⟨306, 256, 8, 8, 32⟩,
  ⟨306, 258, 6, 8, 48⟩,
  ⟨306, 272, 6, 8, 46⟩,
  ⟨306, 274, 6, 8, 46⟩,
  ⟨306, 288, 6, 8, 46⟩,
  ⟨306, 290, 6, 8, 46⟩,
  ⟨307, 1, 6, 6, 38⟩,
  ⟨307, 2, 6, 6, 38⟩,
  ⟨307, 16, 6, 6, 38⟩,
  ⟨307, 17, 6, 6, 58⟩,
  ⟨307, 18, 6, 8, 56⟩,
  ⟨307, 32, 6, 6, 38⟩,
  ⟨307, 33, 6, 6, 60⟩,
  ⟨307, 34, 6, 6, 58⟩,
  ⟨307, 256, 6, 8, 36⟩,
  ⟨307, 257, 6, 8, 56⟩,
  ⟨307, 258, 6, 8, 54⟩,
  ⟨307, 272, 6, 8, 54⟩,
  ⟨307, 273, 4, 8, 62⟩,
  ⟨307, 274, 4, 8, 56⟩,
  ⟨307, 288, 6, 8, 56⟩,
  ⟨307, 289, 6, 8, 64⟩,
  ⟨307, 290, 4, 8, 62⟩,
  ⟨308, 4, 8, 6, 30⟩,
  ⟨308, 16, 8, 6, 32⟩,
  ⟨308, 20, 8, 8, 48⟩,
  ⟨308, 32, 8, 8, 32⟩,
  ⟨308, 36, 8, 8, 48⟩,
  ⟨308, 256, 6, 8, 32⟩,
  ⟨308, 260, 6, 8, 46⟩,
  ⟨308, 272, 6, 8, 44⟩,
  ⟨308, 276, 6, 8, 46⟩,
  ⟨308, 288, 6, 8, 42⟩,
  ⟨308, 292, 6, 8, 44⟩,
  ⟨309, 1, 8, 4, 38⟩,
  ⟨309, 4, 8, 4, 38⟩,
  ⟨309, 5, 6, 6, 60⟩,
  ⟨309, 16, 8, 6, 40⟩,
  ⟨309, 17, 6, 6, 60⟩,
  ⟨309, 20, 6, 6, 62⟩,
  ⟨309, 21, 6, 6, 70⟩,
  ⟨309, 32, 8, 6, 40⟩,
  ⟨309, 33, 6, 6, 62⟩,
  ⟨309, 36, 6, 6, 60⟩,
  ⟨309, 37, 6, 6, 70⟩,
  ⟨309, 256, 6, 8, 36⟩,
  ⟨309, 257, 6, 8, 56⟩,
  ⟨309, 260, 6, 8, 56⟩,
  ⟨309, 261, 6, 8, 64⟩,
  ⟨309, 272, 4, 8, 54⟩,
  ⟨309, 273, 4, 8, 60⟩,
  ⟨309, 276, 4, 8, 60⟩,
  ⟨309, 277, 4, 8, 58⟩,
  ⟨309, 288, 4, 8, 54⟩,
  ⟨309, 289, 4, 8, 60⟩,
  ⟨309, 292, 4, 8, 60⟩,
  ⟨309, 293, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L7Range305Keys : erdos1011PriceS9A4L7Range305Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range305Domain 305 5 := by decide +kernel

theorem erdos1011PriceS9A4L7Range305Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range305Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range305 {R J : Nat}
    (hR : 305 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range305Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range305Keys erdos1011PriceS9A4L7Range305Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range305

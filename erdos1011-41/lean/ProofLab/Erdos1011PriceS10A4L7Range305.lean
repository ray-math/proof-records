import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range305Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range305Table : List Erdos1011PriceWitness := [
  ⟨305, 1, 8, 8, 32⟩,
  ⟨305, 16, 8, 8, 32⟩,
  ⟨305, 17, 8, 8, 48⟩,
  ⟨305, 32, 8, 8, 32⟩,
  ⟨305, 33, 8, 8, 48⟩,
  ⟨305, 256, 8, 8, 32⟩,
  ⟨305, 257, 8, 8, 48⟩,
  ⟨305, 272, 8, 8, 48⟩,
  ⟨305, 273, 8, 8, 48⟩,
  ⟨305, 288, 8, 8, 48⟩,
  ⟨305, 289, 8, 8, 48⟩,
  ⟨306, 2, 8, 8, 32⟩,
  ⟨306, 16, 8, 8, 32⟩,
  ⟨306, 18, 8, 8, 48⟩,
  ⟨306, 32, 8, 8, 32⟩,
  ⟨306, 34, 8, 8, 48⟩,
  ⟨306, 256, 8, 8, 32⟩,
  ⟨306, 258, 8, 8, 48⟩,
  ⟨306, 272, 8, 8, 48⟩,
  ⟨306, 274, 8, 8, 48⟩,
  ⟨306, 288, 8, 8, 48⟩,
  ⟨306, 290, 8, 8, 48⟩,
  ⟨307, 1, 8, 8, 40⟩,
  ⟨307, 2, 8, 8, 40⟩,
  ⟨307, 16, 8, 8, 40⟩,
  ⟨307, 17, 8, 8, 64⟩,
  ⟨307, 18, 8, 8, 64⟩,
  ⟨307, 32, 8, 8, 40⟩,
  ⟨307, 33, 8, 8, 64⟩,
  ⟨307, 34, 8, 8, 64⟩,
  ⟨307, 256, 8, 8, 40⟩,
  ⟨307, 257, 8, 8, 64⟩,
  ⟨307, 258, 8, 8, 64⟩,
  ⟨307, 272, 8, 8, 64⟩,
  ⟨307, 273, 6, 8, 72⟩,
  ⟨307, 274, 6, 8, 68⟩,
  ⟨307, 288, 8, 8, 64⟩,
  ⟨307, 289, 8, 8, 72⟩,
  ⟨307, 290, 6, 8, 72⟩,
  ⟨308, 4, 8, 8, 32⟩,
  ⟨308, 16, 8, 8, 32⟩,
  ⟨308, 20, 8, 8, 48⟩,
  ⟨308, 32, 8, 8, 32⟩,
  ⟨308, 36, 8, 8, 48⟩,
  ⟨308, 256, 8, 8, 32⟩,
  ⟨308, 260, 8, 8, 48⟩,
  ⟨308, 272, 8, 8, 48⟩,
  ⟨308, 276, 8, 8, 48⟩,
  ⟨308, 288, 8, 8, 48⟩,
  ⟨308, 292, 8, 8, 48⟩,
  ⟨309, 1, 8, 6, 40⟩,
  ⟨309, 4, 8, 6, 40⟩,
  ⟨309, 5, 8, 8, 64⟩,
  ⟨309, 16, 8, 8, 40⟩,
  ⟨309, 17, 8, 8, 64⟩,
  ⟨309, 20, 8, 8, 64⟩,
  ⟨309, 21, 8, 8, 72⟩,
  ⟨309, 32, 8, 8, 40⟩,
  ⟨309, 33, 8, 8, 64⟩,
  ⟨309, 36, 8, 8, 64⟩,
  ⟨309, 37, 8, 8, 72⟩,
  ⟨309, 256, 8, 8, 40⟩,
  ⟨309, 257, 8, 8, 64⟩,
  ⟨309, 260, 8, 8, 64⟩,
  ⟨309, 261, 8, 8, 72⟩,
  ⟨309, 272, 6, 8, 64⟩,
  ⟨309, 273, 6, 8, 70⟩,
  ⟨309, 276, 6, 8, 70⟩,
  ⟨309, 277, 6, 8, 64⟩,
  ⟨309, 288, 6, 8, 64⟩,
  ⟨309, 289, 6, 8, 70⟩,
  ⟨309, 292, 6, 8, 70⟩,
  ⟨309, 293, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range305Keys : erdos1011PriceS10A4L7Range305Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range305Domain 305 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range305Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range305Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range305 {R J : Nat}
    (hR : 305 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range305Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range305Keys erdos1011PriceS10A4L7Range305Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range305

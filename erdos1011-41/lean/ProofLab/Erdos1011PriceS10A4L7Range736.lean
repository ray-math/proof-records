import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range736Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range736Table : List Erdos1011PriceWitness := [
  ⟨736, 32, 8, 8, 32⟩,
  ⟨736, 64, 8, 8, 32⟩,
  ⟨736, 128, 8, 8, 32⟩,
  ⟨736, 160, 8, 8, 48⟩,
  ⟨736, 192, 8, 8, 48⟩,
  ⟨736, 512, 8, 8, 32⟩,
  ⟨736, 544, 8, 8, 48⟩,
  ⟨736, 576, 8, 8, 48⟩,
  ⟨736, 640, 8, 8, 48⟩,
  ⟨736, 672, 6, 8, 48⟩,
  ⟨736, 704, 6, 8, 48⟩,
  ⟨737, 1, 8, 6, 40⟩,
  ⟨737, 32, 8, 6, 40⟩,
  ⟨737, 33, 8, 8, 64⟩,
  ⟨737, 64, 8, 8, 40⟩,
  ⟨737, 128, 8, 8, 40⟩,
  ⟨737, 129, 8, 8, 64⟩,
  ⟨737, 160, 8, 8, 64⟩,
  ⟨737, 161, 6, 8, 72⟩,
  ⟨737, 192, 6, 8, 62⟩,
  ⟨737, 512, 8, 8, 40⟩,
  ⟨737, 513, 8, 8, 64⟩,
  ⟨737, 544, 8, 8, 64⟩,
  ⟨737, 545, 6, 8, 72⟩,
  ⟨737, 576, 6, 8, 62⟩,
  ⟨737, 640, 6, 8, 62⟩,
  ⟨737, 641, 6, 8, 68⟩,
  ⟨737, 672, 6, 8, 68⟩,
  ⟨737, 673, 6, 8, 62⟩,
  ⟨737, 704, 6, 8, 64⟩,
  ⟨738, 2, 8, 6, 38⟩,
  ⟨738, 32, 8, 8, 40⟩,
  ⟨738, 34, 8, 8, 64⟩,
  ⟨738, 64, 8, 6, 40⟩,
  ⟨738, 66, 8, 8, 64⟩,
  ⟨738, 128, 8, 8, 40⟩,
  ⟨738, 130, 8, 8, 64⟩,
  ⟨738, 160, 6, 8, 64⟩,
  ⟨738, 162, 6, 8, 72⟩,
  ⟨738, 192, 8, 8, 64⟩,
  ⟨738, 194, 8, 8, 72⟩,
  ⟨738, 512, 8, 8, 40⟩,
  ⟨738, 514, 8, 8, 64⟩,
  ⟨738, 544, 6, 8, 64⟩,
  ⟨738, 546, 6, 8, 72⟩,
  ⟨738, 576, 8, 8, 64⟩,
  ⟨738, 578, 8, 8, 72⟩,
  ⟨738, 640, 6, 8, 58⟩,
  ⟨738, 642, 6, 8, 66⟩,
  ⟨738, 672, 6, 8, 62⟩,
  ⟨738, 674, 6, 8, 58⟩,
  ⟨738, 704, 6, 8, 64⟩,
  ⟨738, 706, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range736Keys : erdos1011PriceS10A4L7Range736Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range736Domain 736 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range736Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range736Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range736 {R J : Nat}
    (hR : 736 ≤ R ∧ R < 739) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range736Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range736Keys erdos1011PriceS10A4L7Range736Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range736

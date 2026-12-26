import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range758Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range758Table : List Erdos1011PriceWitness := [
  ⟨758, 2, 6, 4, 48⟩,
  ⟨758, 4, 6, 4, 48⟩,
  ⟨758, 16, 6, 4, 48⟩,
  ⟨758, 18, 6, 6, 78⟩,
  ⟨758, 20, 6, 6, 80⟩,
  ⟨758, 32, 6, 6, 48⟩,
  ⟨758, 34, 6, 6, 80⟩,
  ⟨758, 36, 6, 6, 80⟩,
  ⟨758, 64, 6, 4, 48⟩,
  ⟨758, 66, 6, 6, 80⟩,
  ⟨758, 68, 6, 6, 78⟩,
  ⟨758, 80, 6, 6, 78⟩,
  ⟨758, 82, 6, 6, 100⟩,
  ⟨758, 84, 6, 6, 100⟩,
  ⟨758, 128, 6, 6, 48⟩,
  ⟨758, 130, 6, 6, 80⟩,
  ⟨758, 132, 6, 6, 80⟩,
  ⟨758, 144, 6, 6, 80⟩,
  ⟨758, 146, 4, 8, 96⟩,
  ⟨758, 148, 4, 8, 96⟩,
  ⟨758, 160, 4, 8, 74⟩,
  ⟨758, 162, 4, 8, 88⟩,
  ⟨758, 164, 4, 8, 88⟩,
  ⟨758, 192, 6, 6, 80⟩,
  ⟨758, 194, 4, 8, 96⟩,
  ⟨758, 196, 4, 8, 96⟩,
  ⟨758, 208, 4, 8, 96⟩,
  ⟨758, 210, 4, 8, 102⟩,
  ⟨758, 212, 4, 8, 102⟩,
  ⟨758, 512, 6, 6, 48⟩,
  ⟨758, 514, 6, 6, 80⟩,
  ⟨758, 516, 6, 6, 80⟩,
  ⟨758, 528, 6, 6, 80⟩,
  ⟨758, 530, 4, 8, 96⟩,
  ⟨758, 532, 4, 8, 96⟩,
  ⟨758, 544, 4, 8, 74⟩,
  ⟨758, 546, 4, 8, 88⟩,
  ⟨758, 548, 4, 8, 88⟩,
  ⟨758, 576, 6, 6, 80⟩,
  ⟨758, 578, 4, 8, 96⟩,
  ⟨758, 580, 4, 8, 96⟩,
  ⟨758, 592, 4, 8, 96⟩,
  ⟨758, 594, 4, 8, 102⟩,
  ⟨758, 596, 4, 8, 102⟩,
  ⟨758, 640, 4, 8, 74⟩,
  ⟨758, 642, 4, 8, 88⟩,
  ⟨758, 644, 4, 8, 88⟩,
  ⟨758, 656, 4, 8, 88⟩,
  ⟨758, 658, 4, 8, 94⟩,
  ⟨758, 660, 4, 8, 94⟩,
  ⟨758, 672, 4, 8, 80⟩,
  ⟨758, 674, 3, 8, 85⟩,
  ⟨758, 676, 3, 8, 85⟩,
  ⟨758, 704, 4, 8, 88⟩,
  ⟨758, 706, 4, 8, 94⟩,
  ⟨758, 708, 4, 8, 94⟩,
  ⟨758, 720, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range758Keys : erdos1011PriceS10A4L7Range758Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range758Domain 758 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range758Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range758Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range758 {R J : Nat}
    (hR : 758 ≤ R ∧ R < 759) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range758Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range758Keys erdos1011PriceS10A4L7Range758Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range758

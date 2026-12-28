import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range886Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range886Table : List Erdos1011PriceWitness := [
  ⟨886, 2, 6, 4, 48⟩,
  ⟨886, 4, 6, 4, 48⟩,
  ⟨886, 16, 6, 4, 48⟩,
  ⟨886, 18, 6, 6, 78⟩,
  ⟨886, 20, 6, 6, 80⟩,
  ⟨886, 32, 6, 6, 48⟩,
  ⟨886, 34, 6, 6, 80⟩,
  ⟨886, 36, 6, 6, 80⟩,
  ⟨886, 64, 6, 4, 48⟩,
  ⟨886, 66, 6, 6, 80⟩,
  ⟨886, 68, 6, 6, 78⟩,
  ⟨886, 80, 6, 6, 78⟩,
  ⟨886, 82, 6, 6, 100⟩,
  ⟨886, 84, 6, 6, 100⟩,
  ⟨886, 256, 6, 6, 48⟩,
  ⟨886, 258, 6, 6, 80⟩,
  ⟨886, 260, 6, 6, 80⟩,
  ⟨886, 272, 6, 6, 80⟩,
  ⟨886, 274, 4, 8, 96⟩,
  ⟨886, 276, 4, 8, 96⟩,
  ⟨886, 288, 4, 8, 74⟩,
  ⟨886, 290, 4, 8, 88⟩,
  ⟨886, 292, 4, 8, 88⟩,
  ⟨886, 320, 6, 6, 80⟩,
  ⟨886, 322, 4, 8, 96⟩,
  ⟨886, 324, 4, 8, 96⟩,
  ⟨886, 336, 4, 8, 96⟩,
  ⟨886, 338, 4, 8, 102⟩,
  ⟨886, 340, 4, 8, 102⟩,
  ⟨886, 512, 6, 6, 48⟩,
  ⟨886, 514, 6, 6, 80⟩,
  ⟨886, 516, 6, 6, 80⟩,
  ⟨886, 528, 6, 6, 80⟩,
  ⟨886, 530, 4, 8, 96⟩,
  ⟨886, 532, 4, 8, 96⟩,
  ⟨886, 544, 4, 8, 74⟩,
  ⟨886, 546, 4, 8, 88⟩,
  ⟨886, 548, 4, 8, 88⟩,
  ⟨886, 576, 6, 6, 80⟩,
  ⟨886, 578, 4, 8, 96⟩,
  ⟨886, 580, 4, 8, 96⟩,
  ⟨886, 592, 4, 8, 96⟩,
  ⟨886, 594, 4, 8, 102⟩,
  ⟨886, 596, 4, 8, 102⟩,
  ⟨886, 768, 4, 8, 74⟩,
  ⟨886, 770, 4, 8, 88⟩,
  ⟨886, 772, 4, 8, 88⟩,
  ⟨886, 784, 4, 8, 88⟩,
  ⟨886, 786, 4, 8, 94⟩,
  ⟨886, 788, 4, 8, 94⟩,
  ⟨886, 800, 4, 8, 80⟩,
  ⟨886, 802, 3, 8, 85⟩,
  ⟨886, 804, 3, 8, 85⟩,
  ⟨886, 832, 4, 8, 88⟩,
  ⟨886, 834, 4, 8, 94⟩,
  ⟨886, 836, 4, 8, 94⟩,
  ⟨886, 848, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range886Keys : erdos1011PriceS10A4L7Range886Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range886Domain 886 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range886Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range886Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range886 {R J : Nat}
    (hR : 886 ≤ R ∧ R < 887) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range886Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range886Keys erdos1011PriceS10A4L7Range886Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range886

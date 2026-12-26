import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range855Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range855Table : List Erdos1011PriceWitness := [
  ⟨855, 1, 6, 6, 50⟩,
  ⟨855, 2, 6, 6, 50⟩,
  ⟨855, 4, 6, 4, 50⟩,
  ⟨855, 5, 6, 6, 82⟩,
  ⟨855, 16, 6, 2, 48⟩,
  ⟨855, 17, 6, 6, 80⟩,
  ⟨855, 18, 6, 6, 80⟩,
  ⟨855, 20, 6, 4, 80⟩,
  ⟨855, 21, 6, 6, 102⟩,
  ⟨855, 64, 6, 4, 50⟩,
  ⟨855, 66, 6, 6, 82⟩,
  ⟨855, 68, 6, 6, 80⟩,
  ⟨855, 80, 6, 4, 80⟩,
  ⟨855, 82, 6, 6, 102⟩,
  ⟨855, 84, 6, 6, 100⟩,
  ⟨855, 256, 6, 6, 50⟩,
  ⟨855, 257, 4, 8, 80⟩,
  ⟨855, 258, 4, 8, 80⟩,
  ⟨855, 260, 6, 6, 82⟩,
  ⟨855, 261, 4, 8, 94⟩,
  ⟨855, 272, 6, 6, 80⟩,
  ⟨855, 273, 4, 8, 96⟩,
  ⟨855, 274, 4, 8, 96⟩,
  ⟨855, 276, 6, 6, 102⟩,
  ⟨855, 277, 4, 8, 102⟩,
  ⟨855, 320, 6, 6, 82⟩,
  ⟨855, 322, 4, 8, 94⟩,
  ⟨855, 324, 4, 8, 102⟩,
  ⟨855, 336, 6, 6, 102⟩,
  ⟨855, 338, 4, 8, 102⟩,
  ⟨855, 340, 4, 8, 110⟩,
  ⟨855, 512, 6, 6, 50⟩,
  ⟨855, 513, 4, 8, 80⟩,
  ⟨855, 514, 4, 8, 80⟩,
  ⟨855, 516, 6, 6, 82⟩,
  ⟨855, 517, 4, 8, 94⟩,
  ⟨855, 528, 6, 6, 80⟩,
  ⟨855, 529, 4, 8, 96⟩,
  ⟨855, 530, 4, 8, 96⟩,
  ⟨855, 532, 6, 6, 102⟩,
  ⟨855, 533, 4, 8, 102⟩,
  ⟨855, 576, 6, 6, 82⟩,
  ⟨855, 578, 4, 8, 94⟩,
  ⟨855, 580, 4, 8, 102⟩,
  ⟨855, 592, 6, 6, 102⟩,
  ⟨855, 594, 4, 8, 102⟩,
  ⟨855, 596, 4, 8, 110⟩,
  ⟨855, 768, 4, 8, 80⟩,
  ⟨855, 769, 4, 8, 86⟩,
  ⟨855, 770, 4, 8, 86⟩,
  ⟨855, 772, 4, 8, 94⟩,
  ⟨855, 773, 4, 8, 92⟩,
  ⟨855, 784, 4, 8, 96⟩,
  ⟨855, 785, 4, 8, 94⟩,
  ⟨855, 786, 4, 8, 94⟩,
  ⟨855, 788, 4, 8, 102⟩,
  ⟨855, 832, 4, 8, 94⟩,
  ⟨855, 834, 4, 8, 92⟩,
  ⟨855, 836, 4, 8, 100⟩,
  ⟨855, 848, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L7Range855Keys : erdos1011PriceS10A4L7Range855Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range855Domain 855 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range855Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range855Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range855 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 856) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range855Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range855Keys erdos1011PriceS10A4L7Range855Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range855

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range890Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range890Table : List Erdos1011PriceWitness := [
  ⟨890, 2, 6, 2, 48⟩,
  ⟨890, 8, 6, 4, 50⟩,
  ⟨890, 10, 6, 4, 80⟩,
  ⟨890, 16, 6, 6, 50⟩,
  ⟨890, 18, 6, 6, 80⟩,
  ⟨890, 32, 6, 6, 50⟩,
  ⟨890, 34, 6, 6, 80⟩,
  ⟨890, 40, 6, 6, 82⟩,
  ⟨890, 42, 6, 6, 102⟩,
  ⟨890, 64, 6, 4, 50⟩,
  ⟨890, 66, 6, 4, 80⟩,
  ⟨890, 72, 6, 6, 80⟩,
  ⟨890, 74, 6, 6, 100⟩,
  ⟨890, 80, 6, 6, 82⟩,
  ⟨890, 82, 6, 6, 102⟩,
  ⟨890, 256, 6, 6, 50⟩,
  ⟨890, 258, 6, 6, 80⟩,
  ⟨890, 264, 6, 6, 82⟩,
  ⟨890, 266, 6, 6, 102⟩,
  ⟨890, 272, 4, 8, 80⟩,
  ⟨890, 274, 4, 8, 96⟩,
  ⟨890, 288, 4, 8, 80⟩,
  ⟨890, 290, 4, 8, 96⟩,
  ⟨890, 296, 4, 8, 94⟩,
  ⟨890, 298, 4, 8, 102⟩,
  ⟨890, 320, 6, 6, 82⟩,
  ⟨890, 322, 6, 6, 102⟩,
  ⟨890, 328, 4, 8, 102⟩,
  ⟨890, 330, 4, 8, 110⟩,
  ⟨890, 336, 4, 8, 94⟩,
  ⟨890, 338, 4, 8, 102⟩,
  ⟨890, 512, 6, 6, 50⟩,
  ⟨890, 514, 6, 6, 80⟩,
  ⟨890, 520, 6, 6, 82⟩,
  ⟨890, 522, 6, 6, 102⟩,
  ⟨890, 528, 4, 8, 80⟩,
  ⟨890, 530, 4, 8, 96⟩,
  ⟨890, 544, 4, 8, 80⟩,
  ⟨890, 546, 4, 8, 96⟩,
  ⟨890, 552, 4, 8, 94⟩,
  ⟨890, 554, 4, 8, 102⟩,
  ⟨890, 576, 6, 6, 82⟩,
  ⟨890, 578, 6, 6, 102⟩,
  ⟨890, 584, 4, 8, 102⟩,
  ⟨890, 586, 4, 8, 110⟩,
  ⟨890, 592, 4, 8, 94⟩,
  ⟨890, 594, 4, 8, 102⟩,
  ⟨890, 768, 4, 8, 80⟩,
  ⟨890, 770, 4, 8, 96⟩,
  ⟨890, 776, 4, 8, 94⟩,
  ⟨890, 778, 4, 8, 102⟩,
  ⟨890, 784, 4, 8, 86⟩,
  ⟨890, 786, 4, 8, 94⟩,
  ⟨890, 800, 4, 8, 86⟩,
  ⟨890, 802, 4, 8, 94⟩,
  ⟨890, 808, 4, 8, 92⟩,
  ⟨890, 832, 4, 8, 94⟩,
  ⟨890, 834, 4, 8, 102⟩,
  ⟨890, 840, 4, 8, 100⟩,
  ⟨890, 848, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L7Range890Keys : erdos1011PriceS10A4L7Range890Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range890Domain 890 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range890Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range890Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range890 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 891) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range890Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range890Keys erdos1011PriceS10A4L7Range890Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range890

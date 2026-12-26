import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range875Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range875Table : List Erdos1011PriceWitness := [
  ⟨875, 1, 6, 6, 50⟩,
  ⟨875, 2, 6, 4, 50⟩,
  ⟨875, 8, 6, 2, 48⟩,
  ⟨875, 9, 6, 6, 80⟩,
  ⟨875, 10, 6, 4, 80⟩,
  ⟨875, 32, 6, 4, 50⟩,
  ⟨875, 33, 6, 6, 82⟩,
  ⟨875, 34, 6, 6, 80⟩,
  ⟨875, 40, 6, 4, 80⟩,
  ⟨875, 41, 6, 6, 102⟩,
  ⟨875, 42, 6, 6, 100⟩,
  ⟨875, 64, 6, 6, 50⟩,
  ⟨875, 66, 6, 6, 82⟩,
  ⟨875, 72, 6, 6, 80⟩,
  ⟨875, 74, 6, 6, 102⟩,
  ⟨875, 256, 6, 6, 50⟩,
  ⟨875, 257, 4, 8, 80⟩,
  ⟨875, 258, 6, 6, 82⟩,
  ⟨875, 264, 6, 6, 80⟩,
  ⟨875, 265, 4, 8, 96⟩,
  ⟨875, 266, 6, 6, 102⟩,
  ⟨875, 288, 6, 6, 82⟩,
  ⟨875, 289, 4, 8, 94⟩,
  ⟨875, 290, 4, 8, 102⟩,
  ⟨875, 296, 6, 6, 102⟩,
  ⟨875, 297, 4, 8, 102⟩,
  ⟨875, 298, 4, 8, 110⟩,
  ⟨875, 320, 4, 8, 80⟩,
  ⟨875, 322, 4, 8, 94⟩,
  ⟨875, 328, 4, 8, 96⟩,
  ⟨875, 330, 4, 8, 102⟩,
  ⟨875, 512, 6, 6, 50⟩,
  ⟨875, 513, 4, 8, 80⟩,
  ⟨875, 514, 6, 6, 82⟩,
  ⟨875, 520, 6, 6, 80⟩,
  ⟨875, 521, 4, 8, 96⟩,
  ⟨875, 522, 6, 6, 102⟩,
  ⟨875, 544, 6, 6, 82⟩,
  ⟨875, 545, 4, 8, 94⟩,
  ⟨875, 546, 4, 8, 102⟩,
  ⟨875, 552, 6, 6, 102⟩,
  ⟨875, 553, 4, 8, 102⟩,
  ⟨875, 554, 4, 8, 110⟩,
  ⟨875, 576, 4, 8, 80⟩,
  ⟨875, 578, 4, 8, 94⟩,
  ⟨875, 584, 4, 8, 96⟩,
  ⟨875, 586, 4, 8, 102⟩,
  ⟨875, 768, 4, 8, 80⟩,
  ⟨875, 769, 4, 8, 86⟩,
  ⟨875, 770, 4, 8, 94⟩,
  ⟨875, 776, 4, 8, 96⟩,
  ⟨875, 777, 4, 8, 94⟩,
  ⟨875, 778, 4, 8, 102⟩,
  ⟨875, 800, 4, 8, 94⟩,
  ⟨875, 801, 4, 8, 92⟩,
  ⟨875, 802, 4, 8, 100⟩,
  ⟨875, 808, 4, 8, 102⟩,
  ⟨875, 832, 4, 8, 86⟩,
  ⟨875, 834, 4, 8, 92⟩,
  ⟨875, 840, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range875Keys : erdos1011PriceS10A4L7Range875Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range875Domain 875 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range875Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range875Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range875 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range875Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range875Keys erdos1011PriceS10A4L7Range875Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range875

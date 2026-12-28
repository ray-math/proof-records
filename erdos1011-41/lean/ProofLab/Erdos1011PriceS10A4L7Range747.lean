import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range747Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range747Table : List Erdos1011PriceWitness := [
  ⟨747, 1, 6, 6, 50⟩,
  ⟨747, 2, 6, 4, 50⟩,
  ⟨747, 8, 6, 2, 48⟩,
  ⟨747, 9, 6, 6, 80⟩,
  ⟨747, 10, 6, 4, 80⟩,
  ⟨747, 32, 6, 4, 50⟩,
  ⟨747, 33, 6, 6, 82⟩,
  ⟨747, 34, 6, 6, 80⟩,
  ⟨747, 40, 6, 4, 80⟩,
  ⟨747, 41, 6, 6, 102⟩,
  ⟨747, 42, 6, 6, 100⟩,
  ⟨747, 64, 6, 6, 50⟩,
  ⟨747, 66, 6, 6, 82⟩,
  ⟨747, 72, 6, 6, 80⟩,
  ⟨747, 74, 6, 6, 102⟩,
  ⟨747, 128, 6, 6, 50⟩,
  ⟨747, 129, 4, 8, 80⟩,
  ⟨747, 130, 6, 6, 82⟩,
  ⟨747, 136, 6, 6, 80⟩,
  ⟨747, 137, 4, 8, 96⟩,
  ⟨747, 138, 6, 6, 102⟩,
  ⟨747, 160, 6, 6, 82⟩,
  ⟨747, 161, 4, 8, 94⟩,
  ⟨747, 162, 4, 8, 102⟩,
  ⟨747, 168, 6, 6, 102⟩,
  ⟨747, 169, 4, 8, 102⟩,
  ⟨747, 170, 4, 8, 110⟩,
  ⟨747, 192, 4, 8, 80⟩,
  ⟨747, 194, 4, 8, 94⟩,
  ⟨747, 200, 4, 8, 96⟩,
  ⟨747, 202, 4, 8, 102⟩,
  ⟨747, 512, 6, 6, 50⟩,
  ⟨747, 513, 4, 8, 80⟩,
  ⟨747, 514, 6, 6, 82⟩,
  ⟨747, 520, 6, 6, 80⟩,
  ⟨747, 521, 4, 8, 96⟩,
  ⟨747, 522, 6, 6, 102⟩,
  ⟨747, 544, 6, 6, 82⟩,
  ⟨747, 545, 4, 8, 94⟩,
  ⟨747, 546, 4, 8, 102⟩,
  ⟨747, 552, 6, 6, 102⟩,
  ⟨747, 553, 4, 8, 102⟩,
  ⟨747, 554, 4, 8, 110⟩,
  ⟨747, 576, 4, 8, 80⟩,
  ⟨747, 578, 4, 8, 94⟩,
  ⟨747, 584, 4, 8, 96⟩,
  ⟨747, 586, 4, 8, 102⟩,
  ⟨747, 640, 4, 8, 80⟩,
  ⟨747, 641, 4, 8, 86⟩,
  ⟨747, 642, 4, 8, 94⟩,
  ⟨747, 648, 4, 8, 96⟩,
  ⟨747, 649, 4, 8, 94⟩,
  ⟨747, 650, 4, 8, 102⟩,
  ⟨747, 672, 4, 8, 94⟩,
  ⟨747, 673, 4, 8, 92⟩,
  ⟨747, 674, 4, 8, 100⟩,
  ⟨747, 680, 4, 8, 102⟩,
  ⟨747, 704, 4, 8, 86⟩,
  ⟨747, 706, 4, 8, 92⟩,
  ⟨747, 712, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range747Keys : erdos1011PriceS10A4L7Range747Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range747Domain 747 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range747Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range747Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range747 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range747Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range747Keys erdos1011PriceS10A4L7Range747Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range747

import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range987Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range987Table : List Erdos1011PriceWitness := [
  ⟨987, 1, 4, 4, 40⟩,
  ⟨987, 2, 4, 2, 40⟩,
  ⟨987, 8, 4, 2, 40⟩,
  ⟨987, 9, 4, 4, 66⟩,
  ⟨987, 10, 4, 4, 66⟩,
  ⟨987, 16, 4, 2, 40⟩,
  ⟨987, 17, 4, 4, 66⟩,
  ⟨987, 18, 4, 4, 64⟩,
  ⟨987, 64, 4, 2, 40⟩,
  ⟨987, 65, 4, 4, 66⟩,
  ⟨987, 66, 4, 4, 64⟩,
  ⟨987, 72, 4, 4, 64⟩,
  ⟨987, 73, 3, 6, 84⟩,
  ⟨987, 74, 4, 4, 84⟩,
  ⟨987, 80, 4, 4, 66⟩,
  ⟨987, 81, 3, 6, 86⟩,
  ⟨987, 82, 4, 4, 84⟩,
  ⟨987, 128, 4, 4, 40⟩,
  ⟨987, 129, 3, 6, 66⟩,
  ⟨987, 130, 4, 4, 66⟩,
  ⟨987, 136, 4, 4, 66⟩,
  ⟨987, 137, 3, 6, 82⟩,
  ⟨987, 138, 3, 6, 86⟩,
  ⟨987, 144, 4, 4, 66⟩,
  ⟨987, 145, 3, 6, 82⟩,
  ⟨987, 146, 3, 6, 84⟩,
  ⟨987, 256, 4, 4, 40⟩,
  ⟨987, 258, 4, 4, 66⟩,
  ⟨987, 264, 4, 4, 66⟩,
  ⟨987, 266, 4, 6, 86⟩,
  ⟨987, 272, 4, 4, 66⟩,
  ⟨987, 274, 4, 6, 84⟩,
  ⟨987, 320, 4, 4, 66⟩,
  ⟨987, 322, 4, 6, 84⟩,
  ⟨987, 328, 4, 6, 84⟩,
  ⟨987, 330, 3, 6, 98⟩,
  ⟨987, 336, 4, 6, 86⟩,
  ⟨987, 338, 3, 6, 98⟩,
  ⟨987, 512, 4, 4, 40⟩,
  ⟨987, 513, 3, 6, 64⟩,
  ⟨987, 514, 4, 4, 66⟩,
  ⟨987, 520, 4, 4, 66⟩,
  ⟨987, 521, 3, 6, 80⟩,
  ⟨987, 522, 3, 6, 84⟩,
  ⟨987, 528, 4, 4, 66⟩,
  ⟨987, 529, 3, 6, 80⟩,
  ⟨987, 530, 3, 6, 82⟩,
  ⟨987, 576, 4, 4, 66⟩,
  ⟨987, 577, 3, 6, 80⟩,
  ⟨987, 578, 3, 6, 82⟩,
  ⟨987, 584, 3, 6, 82⟩,
  ⟨987, 585, 2, 6, 92⟩,
  ⟨987, 586, 3, 6, 94⟩,
  ⟨987, 592, 3, 6, 84⟩,
  ⟨987, 593, 3, 8, 92⟩,
  ⟨987, 594, 3, 6, 94⟩,
  ⟨987, 640, 3, 6, 64⟩,
  ⟨987, 641, 3, 8, 78⟩,
  ⟨987, 642, 3, 6, 80⟩,
  ⟨987, 648, 3, 6, 80⟩,
  ⟨987, 649, 2, 8, 88⟩,
  ⟨987, 650, 3, 8, 92⟩,
  ⟨987, 656, 3, 6, 80⟩,
  ⟨987, 657, 2, 8, 88⟩,
  ⟨987, 658, 2, 6, 92⟩,
  ⟨987, 768, 3, 6, 66⟩,
  ⟨987, 770, 3, 6, 82⟩,
  ⟨987, 776, 3, 6, 82⟩,
  ⟨987, 778, 3, 8, 94⟩,
  ⟨987, 784, 3, 6, 82⟩,
  ⟨987, 786, 3, 6, 94⟩,
  ⟨987, 832, 3, 6, 82⟩,
  ⟨987, 834, 3, 6, 94⟩,
  ⟨987, 840, 3, 6, 94⟩,
  ⟨987, 848, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L9Range987Keys : erdos1011PriceS10A4L9Range987Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range987Domain 987 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range987Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range987Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range987 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range987Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range987Keys erdos1011PriceS10A4L9Range987Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range987

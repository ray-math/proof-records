import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range970Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range970Table : List Erdos1011PriceWitness := [
  ⟨970, 2, 8, 4, 44⟩,
  ⟨970, 8, 8, 4, 46⟩,
  ⟨970, 10, 6, 4, 72⟩,
  ⟨970, 64, 8, 4, 46⟩,
  ⟨970, 66, 6, 4, 72⟩,
  ⟨970, 72, 6, 4, 72⟩,
  ⟨970, 74, 6, 6, 84⟩,
  ⟨970, 128, 6, 8, 46⟩,
  ⟨970, 130, 6, 6, 72⟩,
  ⟨970, 136, 6, 8, 72⟩,
  ⟨970, 138, 6, 8, 86⟩,
  ⟨970, 192, 6, 8, 72⟩,
  ⟨970, 194, 6, 8, 86⟩,
  ⟨970, 200, 6, 8, 86⟩,
  ⟨970, 202, 6, 8, 88⟩,
  ⟨970, 256, 6, 8, 46⟩,
  ⟨970, 258, 6, 6, 72⟩,
  ⟨970, 264, 6, 8, 72⟩,
  ⟨970, 266, 6, 8, 86⟩,
  ⟨970, 320, 6, 8, 72⟩,
  ⟨970, 322, 6, 8, 86⟩,
  ⟨970, 328, 6, 8, 86⟩,
  ⟨970, 330, 6, 8, 88⟩,
  ⟨970, 384, 6, 8, 68⟩,
  ⟨970, 386, 4, 8, 82⟩,
  ⟨970, 392, 4, 8, 80⟩,
  ⟨970, 394, 4, 8, 84⟩,
  ⟨970, 448, 4, 8, 80⟩,
  ⟨970, 450, 4, 8, 84⟩,
  ⟨970, 456, 4, 8, 82⟩,
  ⟨970, 512, 6, 8, 46⟩,
  ⟨970, 514, 6, 6, 72⟩,
  ⟨970, 520, 6, 8, 72⟩,
  ⟨970, 522, 6, 8, 86⟩,
  ⟨970, 576, 6, 8, 72⟩,
  ⟨970, 578, 6, 8, 86⟩,
  ⟨970, 584, 6, 8, 86⟩,
  ⟨970, 586, 6, 8, 88⟩,
  ⟨970, 640, 6, 8, 68⟩,
  ⟨970, 642, 4, 8, 82⟩,
  ⟨970, 648, 4, 8, 80⟩,
  ⟨970, 650, 4, 8, 84⟩,
  ⟨970, 704, 4, 8, 80⟩,
  ⟨970, 706, 4, 8, 84⟩,
  ⟨970, 712, 4, 8, 82⟩,
  ⟨970, 768, 6, 8, 68⟩,
  ⟨970, 770, 4, 8, 82⟩,
  ⟨970, 776, 4, 8, 80⟩,
  ⟨970, 778, 4, 8, 84⟩,
  ⟨970, 832, 4, 8, 80⟩,
  ⟨970, 834, 4, 8, 84⟩,
  ⟨970, 840, 4, 8, 82⟩,
  ⟨970, 896, 3, 8, 63⟩,
  ⟨970, 898, 2, 8, 64⟩,
  ⟨970, 904, 2, 8, 62⟩,
  ⟨970, 960, 2, 8, 62⟩]

theorem erdos1011PriceS10A4L7Range970Keys : erdos1011PriceS10A4L7Range970Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range970Domain 970 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range970Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range970Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range970 {R J : Nat}
    (hR : 970 ≤ R ∧ R < 971) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range970Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range970Keys erdos1011PriceS10A4L7Range970Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range970

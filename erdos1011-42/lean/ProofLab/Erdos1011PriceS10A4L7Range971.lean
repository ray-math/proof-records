import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range971Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range971Table : List Erdos1011PriceWitness := [
  ⟨971, 1, 6, 6, 42⟩,
  ⟨971, 2, 6, 4, 40⟩,
  ⟨971, 8, 6, 2, 40⟩,
  ⟨971, 9, 4, 6, 66⟩,
  ⟨971, 10, 4, 4, 68⟩,
  ⟨971, 64, 6, 4, 42⟩,
  ⟨971, 66, 4, 4, 68⟩,
  ⟨971, 72, 4, 4, 66⟩,
  ⟨971, 74, 4, 6, 82⟩,
  ⟨971, 128, 6, 6, 42⟩,
  ⟨971, 129, 4, 6, 66⟩,
  ⟨971, 130, 4, 6, 66⟩,
  ⟨971, 136, 4, 6, 66⟩,
  ⟨971, 137, 4, 6, 82⟩,
  ⟨971, 138, 4, 6, 82⟩,
  ⟨971, 192, 4, 6, 66⟩,
  ⟨971, 194, 4, 6, 82⟩,
  ⟨971, 200, 4, 6, 80⟩,
  ⟨971, 202, 4, 6, 92⟩,
  ⟨971, 256, 6, 6, 42⟩,
  ⟨971, 257, 4, 6, 66⟩,
  ⟨971, 258, 4, 6, 66⟩,
  ⟨971, 264, 4, 6, 66⟩,
  ⟨971, 265, 4, 6, 82⟩,
  ⟨971, 266, 4, 6, 82⟩,
  ⟨971, 320, 4, 6, 66⟩,
  ⟨971, 322, 4, 6, 82⟩,
  ⟨971, 328, 4, 6, 80⟩,
  ⟨971, 330, 4, 6, 92⟩,
  ⟨971, 384, 4, 6, 66⟩,
  ⟨971, 385, 4, 8, 78⟩,
  ⟨971, 386, 4, 8, 82⟩,
  ⟨971, 392, 4, 6, 82⟩,
  ⟨971, 393, 3, 8, 86⟩,
  ⟨971, 394, 4, 8, 90⟩,
  ⟨971, 448, 4, 8, 80⟩,
  ⟨971, 450, 4, 8, 88⟩,
  ⟨971, 456, 4, 8, 88⟩,
  ⟨971, 512, 6, 6, 42⟩,
  ⟨971, 513, 4, 6, 66⟩,
  ⟨971, 514, 4, 6, 66⟩,
  ⟨971, 520, 4, 6, 66⟩,
  ⟨971, 521, 4, 6, 82⟩,
  ⟨971, 522, 4, 6, 82⟩,
  ⟨971, 576, 4, 6, 66⟩,
  ⟨971, 578, 4, 6, 82⟩,
  ⟨971, 584, 4, 6, 80⟩,
  ⟨971, 586, 4, 6, 92⟩,
  ⟨971, 640, 4, 6, 66⟩,
  ⟨971, 641, 4, 8, 78⟩,
  ⟨971, 642, 4, 8, 82⟩,
  ⟨971, 648, 4, 6, 82⟩,
  ⟨971, 649, 3, 8, 86⟩,
  ⟨971, 650, 4, 8, 90⟩,
  ⟨971, 704, 4, 8, 80⟩,
  ⟨971, 706, 4, 8, 88⟩,
  ⟨971, 712, 4, 8, 88⟩,
  ⟨971, 768, 4, 6, 66⟩,
  ⟨971, 769, 4, 8, 78⟩,
  ⟨971, 770, 4, 8, 82⟩,
  ⟨971, 776, 4, 6, 82⟩,
  ⟨971, 777, 3, 8, 86⟩,
  ⟨971, 778, 4, 8, 90⟩,
  ⟨971, 832, 4, 8, 80⟩,
  ⟨971, 834, 4, 8, 88⟩,
  ⟨971, 840, 4, 8, 88⟩,
  ⟨971, 896, 3, 8, 77⟩,
  ⟨971, 897, 2, 8, 74⟩,
  ⟨971, 898, 2, 8, 82⟩,
  ⟨971, 904, 2, 8, 84⟩,
  ⟨971, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range971Keys : erdos1011PriceS10A4L7Range971Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range971Domain 971 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range971Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range971Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range971 {R J : Nat}
    (hR : 971 ≤ R ∧ R < 972) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range971Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range971Keys erdos1011PriceS10A4L7Range971Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range971

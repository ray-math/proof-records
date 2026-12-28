import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range911Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range911Table : List Erdos1011PriceWitness := [
  ⟨911, 1, 4, 4, 38⟩,
  ⟨911, 2, 4, 4, 38⟩,
  ⟨911, 4, 4, 4, 38⟩,
  ⟨911, 5, 4, 6, 60⟩,
  ⟨911, 8, 4, 4, 38⟩,
  ⟨911, 9, 4, 4, 60⟩,
  ⟨911, 10, 4, 6, 60⟩,
  ⟨911, 128, 4, 4, 38⟩,
  ⟨911, 129, 4, 6, 60⟩,
  ⟨911, 130, 4, 6, 60⟩,
  ⟨911, 132, 4, 6, 60⟩,
  ⟨911, 133, 4, 6, 78⟩,
  ⟨911, 136, 4, 6, 60⟩,
  ⟨911, 137, 4, 6, 76⟩,
  ⟨911, 138, 4, 6, 78⟩,
  ⟨911, 256, 4, 4, 38⟩,
  ⟨911, 257, 4, 6, 60⟩,
  ⟨911, 258, 4, 6, 60⟩,
  ⟨911, 260, 4, 6, 60⟩,
  ⟨911, 261, 4, 6, 78⟩,
  ⟨911, 264, 4, 6, 60⟩,
  ⟨911, 265, 4, 6, 76⟩,
  ⟨911, 266, 4, 6, 78⟩,
  ⟨911, 384, 4, 6, 60⟩,
  ⟨911, 385, 4, 6, 78⟩,
  ⟨911, 386, 4, 8, 76⟩,
  ⟨911, 388, 4, 8, 76⟩,
  ⟨911, 389, 3, 8, 84⟩,
  ⟨911, 392, 4, 6, 78⟩,
  ⟨911, 393, 4, 8, 86⟩,
  ⟨911, 394, 3, 8, 84⟩,
  ⟨911, 512, 4, 4, 38⟩,
  ⟨911, 513, 4, 6, 60⟩,
  ⟨911, 514, 4, 6, 60⟩,
  ⟨911, 516, 4, 6, 60⟩,
  ⟨911, 517, 4, 6, 78⟩,
  ⟨911, 520, 4, 6, 60⟩,
  ⟨911, 521, 4, 6, 76⟩,
  ⟨911, 522, 4, 6, 78⟩,
  ⟨911, 640, 4, 6, 60⟩,
  ⟨911, 641, 4, 6, 78⟩,
  ⟨911, 642, 4, 8, 76⟩,
  ⟨911, 644, 4, 8, 76⟩,
  ⟨911, 645, 3, 8, 84⟩,
  ⟨911, 648, 4, 6, 78⟩,
  ⟨911, 649, 4, 8, 86⟩,
  ⟨911, 650, 3, 8, 84⟩,
  ⟨911, 768, 4, 6, 60⟩,
  ⟨911, 769, 4, 6, 78⟩,
  ⟨911, 770, 4, 8, 76⟩,
  ⟨911, 772, 4, 8, 76⟩,
  ⟨911, 773, 3, 8, 84⟩,
  ⟨911, 776, 4, 6, 78⟩,
  ⟨911, 777, 4, 8, 86⟩,
  ⟨911, 778, 3, 8, 84⟩,
  ⟨911, 896, 3, 8, 76⟩,
  ⟨911, 897, 3, 8, 82⟩,
  ⟨911, 898, 3, 8, 78⟩,
  ⟨911, 900, 3, 8, 78⟩,
  ⟨911, 904, 3, 8, 82⟩,
  ⟨912, 16, 8, 6, 30⟩,
  ⟨912, 128, 8, 8, 32⟩,
  ⟨912, 144, 8, 8, 48⟩,
  ⟨912, 256, 8, 8, 32⟩,
  ⟨912, 272, 8, 8, 48⟩,
  ⟨912, 384, 6, 8, 48⟩,
  ⟨912, 400, 8, 8, 48⟩,
  ⟨912, 512, 8, 8, 32⟩,
  ⟨912, 528, 8, 8, 48⟩,
  ⟨912, 640, 6, 8, 48⟩,
  ⟨912, 656, 8, 8, 48⟩,
  ⟨912, 768, 6, 8, 48⟩,
  ⟨912, 784, 8, 8, 48⟩,
  ⟨912, 896, 4, 8, 42⟩,
  ⟨912, 912, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range911Keys : erdos1011PriceS10A4L7Range911Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range911Domain 911 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range911Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range911Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range911 {R J : Nat}
    (hR : 911 ≤ R ∧ R < 913) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range911Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range911Keys erdos1011PriceS10A4L7Range911Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range911

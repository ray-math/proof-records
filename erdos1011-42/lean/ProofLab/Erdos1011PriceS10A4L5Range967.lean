import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range967Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range967Table : List Erdos1011PriceWitness := [
  ⟨967, 1, 6, 4, 42⟩,
  ⟨967, 2, 6, 6, 42⟩,
  ⟨967, 4, 6, 4, 42⟩,
  ⟨967, 5, 4, 6, 72⟩,
  ⟨967, 64, 6, 6, 42⟩,
  ⟨967, 65, 4, 6, 72⟩,
  ⟨967, 66, 4, 6, 72⟩,
  ⟨967, 68, 4, 6, 72⟩,
  ⟨967, 69, 4, 6, 88⟩,
  ⟨967, 128, 6, 6, 42⟩,
  ⟨967, 129, 4, 6, 72⟩,
  ⟨967, 130, 4, 6, 72⟩,
  ⟨967, 132, 4, 6, 72⟩,
  ⟨967, 133, 4, 6, 88⟩,
  ⟨967, 192, 4, 6, 72⟩,
  ⟨967, 193, 4, 8, 86⟩,
  ⟨967, 194, 4, 8, 84⟩,
  ⟨967, 196, 4, 8, 86⟩,
  ⟨967, 197, 4, 8, 92⟩,
  ⟨967, 256, 6, 6, 42⟩,
  ⟨967, 257, 4, 6, 72⟩,
  ⟨967, 258, 4, 6, 72⟩,
  ⟨967, 260, 4, 6, 72⟩,
  ⟨967, 261, 4, 6, 88⟩,
  ⟨967, 320, 4, 6, 72⟩,
  ⟨967, 321, 4, 8, 86⟩,
  ⟨967, 322, 4, 8, 84⟩,
  ⟨967, 324, 4, 8, 86⟩,
  ⟨967, 325, 4, 8, 92⟩,
  ⟨967, 384, 4, 6, 72⟩,
  ⟨967, 385, 4, 8, 86⟩,
  ⟨967, 386, 4, 8, 84⟩,
  ⟨967, 388, 4, 8, 86⟩,
  ⟨967, 389, 4, 8, 92⟩,
  ⟨967, 448, 4, 8, 84⟩,
  ⟨967, 449, 4, 8, 90⟩,
  ⟨967, 450, 4, 8, 88⟩,
  ⟨967, 452, 4, 8, 90⟩,
  ⟨967, 512, 6, 6, 42⟩,
  ⟨967, 513, 4, 6, 72⟩,
  ⟨967, 514, 4, 6, 72⟩,
  ⟨967, 516, 4, 6, 72⟩,
  ⟨967, 517, 4, 6, 88⟩,
  ⟨967, 576, 4, 6, 72⟩,
  ⟨967, 577, 4, 8, 86⟩,
  ⟨967, 578, 4, 8, 84⟩,
  ⟨967, 580, 4, 8, 86⟩,
  ⟨967, 581, 4, 8, 92⟩,
  ⟨967, 640, 4, 6, 72⟩,
  ⟨967, 641, 4, 8, 86⟩,
  ⟨967, 642, 4, 8, 84⟩,
  ⟨967, 644, 4, 8, 86⟩,
  ⟨967, 645, 4, 8, 92⟩,
  ⟨967, 704, 4, 8, 84⟩,
  ⟨967, 705, 4, 8, 90⟩,
  ⟨967, 706, 4, 8, 88⟩,
  ⟨967, 708, 4, 8, 90⟩,
  ⟨967, 768, 4, 6, 72⟩,
  ⟨967, 769, 4, 8, 86⟩,
  ⟨967, 770, 4, 8, 84⟩,
  ⟨967, 772, 4, 8, 86⟩,
  ⟨967, 773, 4, 8, 92⟩,
  ⟨967, 832, 4, 8, 84⟩,
  ⟨967, 833, 4, 8, 90⟩,
  ⟨967, 834, 4, 8, 88⟩,
  ⟨967, 836, 4, 8, 90⟩,
  ⟨967, 896, 4, 8, 84⟩,
  ⟨967, 897, 4, 8, 90⟩,
  ⟨967, 898, 4, 8, 88⟩,
  ⟨967, 900, 4, 8, 90⟩,
  ⟨967, 960, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range967Keys : erdos1011PriceS10A4L5Range967Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range967Domain 967 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range967Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range967Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range967 {R J : Nat}
    (hR : 967 ≤ R ∧ R < 968) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range967Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range967Keys erdos1011PriceS10A4L5Range967Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range967

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range505Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range505Table : List Erdos1011PriceWitness := [
  ⟨505, 1, 6, 4, 42⟩,
  ⟨505, 8, 6, 4, 42⟩,
  ⟨505, 9, 4, 6, 72⟩,
  ⟨505, 16, 6, 6, 42⟩,
  ⟨505, 32, 6, 6, 42⟩,
  ⟨505, 33, 4, 6, 72⟩,
  ⟨505, 40, 4, 6, 72⟩,
  ⟨505, 41, 4, 6, 88⟩,
  ⟨505, 48, 4, 6, 72⟩,
  ⟨505, 64, 6, 6, 42⟩,
  ⟨505, 65, 4, 6, 72⟩,
  ⟨505, 72, 4, 6, 72⟩,
  ⟨505, 73, 4, 6, 88⟩,
  ⟨505, 80, 4, 6, 72⟩,
  ⟨505, 96, 4, 6, 72⟩,
  ⟨505, 97, 4, 8, 86⟩,
  ⟨505, 104, 4, 8, 86⟩,
  ⟨505, 105, 4, 8, 92⟩,
  ⟨505, 112, 4, 8, 84⟩,
  ⟨505, 128, 6, 6, 42⟩,
  ⟨505, 129, 4, 6, 72⟩,
  ⟨505, 136, 4, 6, 72⟩,
  ⟨505, 137, 4, 6, 88⟩,
  ⟨505, 144, 4, 6, 72⟩,
  ⟨505, 160, 4, 6, 72⟩,
  ⟨505, 161, 4, 8, 86⟩,
  ⟨505, 168, 4, 8, 86⟩,
  ⟨505, 169, 4, 8, 92⟩,
  ⟨505, 176, 4, 8, 84⟩,
  ⟨505, 192, 4, 6, 72⟩,
  ⟨505, 193, 4, 8, 86⟩,
  ⟨505, 200, 4, 8, 86⟩,
  ⟨505, 201, 4, 8, 92⟩,
  ⟨505, 208, 4, 8, 84⟩,
  ⟨505, 224, 4, 8, 84⟩,
  ⟨505, 225, 4, 8, 90⟩,
  ⟨505, 232, 4, 8, 90⟩,
  ⟨505, 240, 4, 8, 88⟩,
  ⟨505, 256, 6, 6, 42⟩,
  ⟨505, 257, 4, 6, 72⟩,
  ⟨505, 264, 4, 6, 72⟩,
  ⟨505, 265, 4, 6, 88⟩,
  ⟨505, 272, 4, 6, 72⟩,
  ⟨505, 288, 4, 6, 72⟩,
  ⟨505, 289, 4, 8, 86⟩,
  ⟨505, 296, 4, 8, 86⟩,
  ⟨505, 297, 4, 8, 92⟩,
  ⟨505, 304, 4, 8, 84⟩,
  ⟨505, 320, 4, 6, 72⟩,
  ⟨505, 321, 4, 8, 86⟩,
  ⟨505, 328, 4, 8, 86⟩,
  ⟨505, 329, 4, 8, 92⟩,
  ⟨505, 336, 4, 8, 84⟩,
  ⟨505, 352, 4, 8, 84⟩,
  ⟨505, 353, 4, 8, 90⟩,
  ⟨505, 360, 4, 8, 90⟩,
  ⟨505, 368, 4, 8, 88⟩,
  ⟨505, 384, 4, 6, 72⟩,
  ⟨505, 385, 4, 8, 86⟩,
  ⟨505, 392, 4, 8, 86⟩,
  ⟨505, 393, 4, 8, 92⟩,
  ⟨505, 400, 4, 8, 84⟩,
  ⟨505, 416, 4, 8, 84⟩,
  ⟨505, 417, 4, 8, 90⟩,
  ⟨505, 424, 4, 8, 90⟩,
  ⟨505, 432, 4, 8, 88⟩,
  ⟨505, 448, 4, 8, 84⟩,
  ⟨505, 449, 4, 8, 90⟩,
  ⟨505, 456, 4, 8, 90⟩,
  ⟨505, 464, 4, 8, 88⟩,
  ⟨505, 480, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range505Keys : erdos1011PriceS10A4L5Range505Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range505Domain 505 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range505Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range505Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range505 {R J : Nat}
    (hR : 505 ≤ R ∧ R < 506) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range505Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range505Keys erdos1011PriceS10A4L5Range505Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range505

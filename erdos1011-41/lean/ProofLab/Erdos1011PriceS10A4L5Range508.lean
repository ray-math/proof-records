import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range508Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range508Table : List Erdos1011PriceWitness := [
  ⟨508, 4, 6, 4, 42⟩,
  ⟨508, 8, 6, 6, 42⟩,
  ⟨508, 16, 6, 4, 42⟩,
  ⟨508, 20, 4, 6, 72⟩,
  ⟨508, 32, 6, 6, 42⟩,
  ⟨508, 36, 4, 6, 72⟩,
  ⟨508, 40, 4, 6, 72⟩,
  ⟨508, 48, 4, 6, 72⟩,
  ⟨508, 52, 4, 6, 88⟩,
  ⟨508, 64, 6, 6, 42⟩,
  ⟨508, 68, 4, 6, 72⟩,
  ⟨508, 72, 4, 6, 72⟩,
  ⟨508, 80, 4, 6, 72⟩,
  ⟨508, 84, 4, 6, 88⟩,
  ⟨508, 96, 4, 6, 72⟩,
  ⟨508, 100, 4, 8, 86⟩,
  ⟨508, 104, 4, 8, 84⟩,
  ⟨508, 112, 4, 8, 86⟩,
  ⟨508, 116, 4, 8, 92⟩,
  ⟨508, 128, 6, 6, 42⟩,
  ⟨508, 132, 4, 6, 72⟩,
  ⟨508, 136, 4, 6, 72⟩,
  ⟨508, 144, 4, 6, 72⟩,
  ⟨508, 148, 4, 6, 88⟩,
  ⟨508, 160, 4, 6, 72⟩,
  ⟨508, 164, 4, 8, 86⟩,
  ⟨508, 168, 4, 8, 84⟩,
  ⟨508, 176, 4, 8, 86⟩,
  ⟨508, 180, 4, 8, 92⟩,
  ⟨508, 192, 4, 6, 72⟩,
  ⟨508, 196, 4, 8, 86⟩,
  ⟨508, 200, 4, 8, 84⟩,
  ⟨508, 208, 4, 8, 86⟩,
  ⟨508, 212, 4, 8, 92⟩,
  ⟨508, 224, 4, 8, 84⟩,
  ⟨508, 228, 4, 8, 90⟩,
  ⟨508, 232, 4, 8, 88⟩,
  ⟨508, 240, 4, 8, 90⟩,
  ⟨508, 256, 6, 6, 42⟩,
  ⟨508, 260, 4, 6, 72⟩,
  ⟨508, 264, 4, 6, 72⟩,
  ⟨508, 272, 4, 6, 72⟩,
  ⟨508, 276, 4, 6, 88⟩,
  ⟨508, 288, 4, 6, 72⟩,
  ⟨508, 292, 4, 8, 86⟩,
  ⟨508, 296, 4, 8, 84⟩,
  ⟨508, 304, 4, 8, 86⟩,
  ⟨508, 308, 4, 8, 92⟩,
  ⟨508, 320, 4, 6, 72⟩,
  ⟨508, 324, 4, 8, 86⟩,
  ⟨508, 328, 4, 8, 84⟩,
  ⟨508, 336, 4, 8, 86⟩,
  ⟨508, 340, 4, 8, 92⟩,
  ⟨508, 352, 4, 8, 84⟩,
  ⟨508, 356, 4, 8, 90⟩,
  ⟨508, 360, 4, 8, 88⟩,
  ⟨508, 368, 4, 8, 90⟩,
  ⟨508, 384, 4, 6, 72⟩,
  ⟨508, 388, 4, 8, 86⟩,
  ⟨508, 392, 4, 8, 84⟩,
  ⟨508, 400, 4, 8, 86⟩,
  ⟨508, 404, 4, 8, 92⟩,
  ⟨508, 416, 4, 8, 84⟩,
  ⟨508, 420, 4, 8, 90⟩,
  ⟨508, 424, 4, 8, 88⟩,
  ⟨508, 432, 4, 8, 90⟩,
  ⟨508, 448, 4, 8, 84⟩,
  ⟨508, 452, 4, 8, 90⟩,
  ⟨508, 456, 4, 8, 88⟩,
  ⟨508, 464, 4, 8, 90⟩,
  ⟨508, 480, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range508Keys : erdos1011PriceS10A4L5Range508Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range508Domain 508 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range508Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range508Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range508 {R J : Nat}
    (hR : 508 ≤ R ∧ R < 509) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range508Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range508Keys erdos1011PriceS10A4L5Range508Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range508

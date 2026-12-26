import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange877Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange877Table : List Erdos1011PriceWitness := [
  ⟨877, 1, 6, 4, 48⟩,
  ⟨877, 4, 6, 4, 48⟩,
  ⟨877, 5, 6, 6, 80⟩,
  ⟨877, 8, 6, 4, 48⟩,
  ⟨877, 9, 6, 6, 78⟩,
  ⟨877, 32, 6, 4, 48⟩,
  ⟨877, 33, 6, 6, 78⟩,
  ⟨877, 36, 6, 6, 78⟩,
  ⟨877, 37, 6, 6, 100⟩,
  ⟨877, 40, 6, 6, 80⟩,
  ⟨877, 41, 6, 6, 100⟩,
  ⟨877, 64, 6, 6, 48⟩,
  ⟨877, 68, 6, 6, 80⟩,
  ⟨877, 72, 6, 6, 80⟩,
  ⟨877, 256, 6, 6, 48⟩,
  ⟨877, 257, 6, 6, 80⟩,
  ⟨877, 260, 6, 6, 80⟩,
  ⟨877, 261, 4, 8, 100⟩,
  ⟨877, 264, 6, 6, 80⟩,
  ⟨877, 265, 4, 8, 98⟩,
  ⟨877, 288, 6, 6, 80⟩,
  ⟨877, 289, 4, 8, 98⟩,
  ⟨877, 292, 4, 8, 98⟩,
  ⟨877, 293, 4, 8, 108⟩,
  ⟨877, 296, 4, 8, 100⟩,
  ⟨877, 297, 4, 8, 108⟩,
  ⟨877, 320, 4, 8, 76⟩,
  ⟨877, 324, 4, 8, 92⟩,
  ⟨877, 328, 4, 8, 92⟩,
  ⟨877, 512, 6, 6, 48⟩,
  ⟨877, 513, 6, 6, 80⟩,
  ⟨877, 516, 6, 6, 80⟩,
  ⟨877, 517, 4, 8, 100⟩,
  ⟨877, 520, 6, 6, 80⟩,
  ⟨877, 521, 4, 8, 98⟩,
  ⟨877, 544, 6, 6, 80⟩,
  ⟨877, 545, 4, 8, 98⟩,
  ⟨877, 548, 4, 8, 98⟩,
  ⟨877, 549, 4, 8, 108⟩,
  ⟨877, 552, 4, 8, 100⟩,
  ⟨877, 553, 4, 8, 108⟩,
  ⟨877, 576, 4, 8, 76⟩,
  ⟨877, 580, 4, 8, 92⟩,
  ⟨877, 584, 4, 8, 92⟩,
  ⟨877, 768, 4, 8, 76⟩,
  ⟨877, 769, 4, 8, 92⟩,
  ⟨877, 772, 4, 8, 92⟩,
  ⟨877, 773, 4, 10, 104⟩,
  ⟨877, 776, 4, 8, 92⟩,
  ⟨877, 777, 4, 8, 102⟩,
  ⟨877, 800, 4, 8, 92⟩,
  ⟨877, 801, 4, 8, 102⟩,
  ⟨877, 804, 4, 8, 102⟩,
  ⟨877, 805, 4, 10, 106⟩,
  ⟨877, 808, 4, 10, 104⟩,
  ⟨877, 809, 4, 10, 106⟩,
  ⟨877, 832, 4, 10, 88⟩,
  ⟨877, 836, 3, 10, 97⟩,
  ⟨877, 840, 3, 10, 97⟩]

theorem erdos1011PriceS10A6L7EdgeRange877Keys : erdos1011PriceS10A6L7EdgeRange877Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange877Domain 877 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange877Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange877Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange877 {R J : Nat}
    (hR : 877 ≤ R ∧ R < 878) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange877Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange877Keys erdos1011PriceS10A6L7EdgeRange877Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange877

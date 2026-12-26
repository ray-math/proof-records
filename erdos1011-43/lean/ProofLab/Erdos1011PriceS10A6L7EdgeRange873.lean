import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange873Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange873Table : List Erdos1011PriceWitness := [
  ⟨873, 1, 8, 6, 48⟩,
  ⟨873, 8, 8, 4, 46⟩,
  ⟨873, 9, 6, 6, 74⟩,
  ⟨873, 32, 8, 6, 46⟩,
  ⟨873, 33, 6, 6, 76⟩,
  ⟨873, 40, 6, 6, 76⟩,
  ⟨873, 41, 6, 8, 90⟩,
  ⟨873, 64, 6, 8, 48⟩,
  ⟨873, 72, 6, 8, 74⟩,
  ⟨873, 256, 6, 8, 48⟩,
  ⟨873, 257, 6, 8, 74⟩,
  ⟨873, 264, 6, 8, 74⟩,
  ⟨873, 265, 6, 8, 88⟩,
  ⟨873, 288, 6, 8, 74⟩,
  ⟨873, 289, 6, 8, 90⟩,
  ⟨873, 296, 6, 8, 90⟩,
  ⟨873, 297, 6, 8, 96⟩,
  ⟨873, 320, 6, 8, 74⟩,
  ⟨873, 328, 6, 8, 90⟩,
  ⟨873, 512, 6, 8, 48⟩,
  ⟨873, 513, 6, 8, 74⟩,
  ⟨873, 520, 6, 8, 74⟩,
  ⟨873, 521, 6, 8, 88⟩,
  ⟨873, 544, 6, 8, 74⟩,
  ⟨873, 545, 6, 8, 90⟩,
  ⟨873, 552, 6, 8, 90⟩,
  ⟨873, 553, 6, 8, 96⟩,
  ⟨873, 576, 6, 8, 74⟩,
  ⟨873, 584, 6, 8, 90⟩,
  ⟨873, 768, 6, 8, 74⟩,
  ⟨873, 769, 6, 10, 90⟩,
  ⟨873, 776, 6, 8, 90⟩,
  ⟨873, 777, 6, 10, 94⟩,
  ⟨873, 800, 6, 10, 90⟩,
  ⟨873, 801, 4, 10, 96⟩,
  ⟨873, 808, 6, 10, 96⟩,
  ⟨873, 809, 6, 10, 92⟩,
  ⟨873, 832, 4, 10, 86⟩,
  ⟨873, 840, 4, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange873Keys : erdos1011PriceS10A6L7EdgeRange873Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange873Domain 873 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange873Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange873Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange873 {R J : Nat}
    (hR : 873 ≤ R ∧ R < 874) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange873Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange873Keys erdos1011PriceS10A6L7EdgeRange873Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange873

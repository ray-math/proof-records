import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange444Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 8, 6, 48⟩,
  ⟨444, 8, 8, 8, 48⟩,
  ⟨444, 16, 8, 6, 48⟩,
  ⟨444, 20, 6, 8, 80⟩,
  ⟨444, 32, 8, 8, 48⟩,
  ⟨444, 36, 6, 8, 80⟩,
  ⟨444, 40, 6, 8, 80⟩,
  ⟨444, 48, 6, 8, 80⟩,
  ⟨444, 52, 6, 8, 96⟩,
  ⟨444, 128, 8, 8, 48⟩,
  ⟨444, 132, 6, 8, 80⟩,
  ⟨444, 136, 6, 8, 80⟩,
  ⟨444, 144, 6, 8, 80⟩,
  ⟨444, 148, 6, 8, 96⟩,
  ⟨444, 160, 6, 8, 80⟩,
  ⟨444, 164, 6, 10, 96⟩,
  ⟨444, 168, 6, 10, 96⟩,
  ⟨444, 176, 6, 10, 96⟩,
  ⟨444, 180, 6, 10, 102⟩,
  ⟨444, 256, 8, 8, 48⟩,
  ⟨444, 260, 6, 8, 80⟩,
  ⟨444, 264, 6, 8, 80⟩,
  ⟨444, 272, 6, 8, 80⟩,
  ⟨444, 276, 6, 8, 96⟩,
  ⟨444, 288, 6, 8, 80⟩,
  ⟨444, 292, 6, 10, 96⟩,
  ⟨444, 296, 6, 10, 96⟩,
  ⟨444, 304, 6, 10, 96⟩,
  ⟨444, 308, 6, 10, 102⟩,
  ⟨444, 384, 6, 8, 80⟩,
  ⟨444, 388, 6, 10, 96⟩,
  ⟨444, 392, 6, 10, 96⟩,
  ⟨444, 400, 6, 10, 96⟩,
  ⟨444, 404, 6, 10, 102⟩,
  ⟨444, 416, 6, 10, 96⟩,
  ⟨444, 420, 6, 12, 102⟩,
  ⟨444, 424, 4, 12, 100⟩,
  ⟨444, 432, 6, 12, 102⟩,
  ⟨444, 436, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange444Keys : erdos1011PriceS10A6L5StarRange444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange444Domain 444 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange444Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange444Keys erdos1011PriceS10A6L5StarRange444Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange444

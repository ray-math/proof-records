import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange828Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange828Table : List Erdos1011PriceWitness := [
  ⟨828, 4, 8, 6, 48⟩,
  ⟨828, 8, 8, 8, 48⟩,
  ⟨828, 16, 8, 6, 48⟩,
  ⟨828, 20, 6, 8, 80⟩,
  ⟨828, 32, 8, 8, 48⟩,
  ⟨828, 36, 6, 8, 80⟩,
  ⟨828, 40, 6, 8, 80⟩,
  ⟨828, 48, 6, 8, 80⟩,
  ⟨828, 52, 6, 8, 96⟩,
  ⟨828, 256, 8, 8, 48⟩,
  ⟨828, 260, 6, 8, 80⟩,
  ⟨828, 264, 6, 8, 80⟩,
  ⟨828, 272, 6, 8, 80⟩,
  ⟨828, 276, 6, 8, 96⟩,
  ⟨828, 288, 6, 8, 80⟩,
  ⟨828, 292, 6, 10, 96⟩,
  ⟨828, 296, 6, 10, 96⟩,
  ⟨828, 304, 6, 10, 96⟩,
  ⟨828, 308, 6, 10, 102⟩,
  ⟨828, 512, 8, 8, 48⟩,
  ⟨828, 516, 6, 8, 80⟩,
  ⟨828, 520, 6, 8, 80⟩,
  ⟨828, 528, 6, 8, 80⟩,
  ⟨828, 532, 6, 8, 96⟩,
  ⟨828, 544, 6, 8, 80⟩,
  ⟨828, 548, 6, 10, 96⟩,
  ⟨828, 552, 6, 10, 96⟩,
  ⟨828, 560, 6, 10, 96⟩,
  ⟨828, 564, 6, 10, 102⟩,
  ⟨828, 768, 6, 8, 80⟩,
  ⟨828, 772, 6, 10, 96⟩,
  ⟨828, 776, 6, 10, 96⟩,
  ⟨828, 784, 6, 10, 96⟩,
  ⟨828, 788, 6, 10, 102⟩,
  ⟨828, 800, 6, 10, 96⟩,
  ⟨828, 804, 6, 12, 102⟩,
  ⟨828, 808, 4, 12, 100⟩,
  ⟨828, 816, 6, 12, 102⟩,
  ⟨828, 820, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange828Keys : erdos1011PriceS10A6L5StarRange828Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange828Domain 828 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange828Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange828Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange828 {R J : Nat}
    (hR : 828 ≤ R ∧ R < 829) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange828Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange828Keys erdos1011PriceS10A6L5StarRange828Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange828

import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange876Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange876Table : List Erdos1011PriceWitness := [
  ⟨876, 4, 6, 6, 48⟩,
  ⟨876, 8, 8, 6, 46⟩,
  ⟨876, 32, 8, 6, 46⟩,
  ⟨876, 36, 6, 6, 74⟩,
  ⟨876, 40, 6, 6, 76⟩,
  ⟨876, 64, 6, 6, 48⟩,
  ⟨876, 68, 6, 8, 72⟩,
  ⟨876, 72, 6, 6, 74⟩,
  ⟨876, 256, 6, 8, 46⟩,
  ⟨876, 260, 6, 8, 72⟩,
  ⟨876, 264, 6, 8, 72⟩,
  ⟨876, 288, 6, 8, 72⟩,
  ⟨876, 292, 6, 8, 88⟩,
  ⟨876, 296, 6, 8, 90⟩,
  ⟨876, 320, 6, 8, 72⟩,
  ⟨876, 324, 6, 8, 88⟩,
  ⟨876, 328, 6, 8, 88⟩,
  ⟨876, 512, 6, 8, 46⟩,
  ⟨876, 516, 6, 8, 72⟩,
  ⟨876, 520, 6, 8, 72⟩,
  ⟨876, 544, 6, 8, 72⟩,
  ⟨876, 548, 6, 8, 88⟩,
  ⟨876, 552, 6, 8, 90⟩,
  ⟨876, 576, 6, 8, 72⟩,
  ⟨876, 580, 6, 8, 88⟩,
  ⟨876, 584, 6, 8, 88⟩,
  ⟨876, 768, 6, 8, 72⟩,
  ⟨876, 772, 4, 10, 86⟩,
  ⟨876, 776, 6, 10, 88⟩,
  ⟨876, 800, 6, 10, 88⟩,
  ⟨876, 804, 4, 10, 90⟩,
  ⟨876, 808, 4, 10, 96⟩,
  ⟨876, 832, 4, 10, 86⟩,
  ⟨876, 836, 4, 10, 86⟩,
  ⟨876, 840, 4, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange876Keys : erdos1011PriceS10A6L7EdgeRange876Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange876Domain 876 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange876Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange876Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange876 {R J : Nat}
    (hR : 876 ≤ R ∧ R < 877) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange876Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange876Keys erdos1011PriceS10A6L7EdgeRange876Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange876

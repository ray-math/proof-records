import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange725Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange725Table : List Erdos1011PriceWitness := [
  ⟨725, 1, 8, 6, 54⟩,
  ⟨725, 4, 8, 4, 52⟩,
  ⟨725, 5, 8, 6, 86⟩,
  ⟨725, 16, 8, 6, 54⟩,
  ⟨725, 20, 8, 6, 86⟩,
  ⟨725, 64, 8, 8, 54⟩,
  ⟨725, 65, 8, 8, 88⟩,
  ⟨725, 68, 8, 8, 86⟩,
  ⟨725, 69, 8, 8, 106⟩,
  ⟨725, 80, 8, 8, 88⟩,
  ⟨725, 84, 8, 8, 106⟩,
  ⟨725, 128, 8, 8, 54⟩,
  ⟨725, 129, 8, 8, 88⟩,
  ⟨725, 132, 8, 8, 86⟩,
  ⟨725, 133, 8, 8, 106⟩,
  ⟨725, 144, 8, 8, 88⟩,
  ⟨725, 148, 8, 8, 106⟩,
  ⟨725, 192, 6, 10, 86⟩,
  ⟨725, 193, 6, 10, 102⟩,
  ⟨725, 196, 6, 10, 102⟩,
  ⟨725, 197, 6, 10, 108⟩,
  ⟨725, 208, 6, 10, 102⟩,
  ⟨725, 212, 6, 10, 108⟩,
  ⟨725, 512, 8, 8, 54⟩,
  ⟨725, 513, 8, 8, 88⟩,
  ⟨725, 516, 8, 8, 86⟩,
  ⟨725, 517, 8, 8, 106⟩,
  ⟨725, 528, 8, 8, 88⟩,
  ⟨725, 532, 8, 8, 106⟩,
  ⟨725, 576, 6, 10, 86⟩,
  ⟨725, 577, 6, 10, 102⟩,
  ⟨725, 580, 6, 10, 102⟩,
  ⟨725, 581, 6, 10, 108⟩,
  ⟨725, 592, 6, 10, 102⟩,
  ⟨725, 596, 6, 10, 108⟩,
  ⟨725, 640, 6, 10, 86⟩,
  ⟨725, 641, 6, 10, 102⟩,
  ⟨725, 644, 6, 10, 102⟩,
  ⟨725, 645, 6, 10, 108⟩,
  ⟨725, 656, 6, 10, 102⟩,
  ⟨725, 660, 6, 10, 108⟩,
  ⟨725, 704, 4, 12, 94⟩,
  ⟨725, 705, 4, 12, 92⟩,
  ⟨725, 708, 4, 12, 100⟩,
  ⟨725, 709, 4, 12, 90⟩,
  ⟨725, 720, 4, 12, 92⟩,
  ⟨725, 724, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange725Keys : erdos1011PriceS10A6L5StarRange725Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange725Domain 725 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange725Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange725Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange725 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange725Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange725Keys erdos1011PriceS10A6L5StarRange725Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange725

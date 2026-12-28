import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange630Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange630Table : List Erdos1011PriceWitness := [
  ⟨630, 2, 8, 6, 54⟩,
  ⟨630, 4, 8, 6, 54⟩,
  ⟨630, 16, 8, 4, 52⟩,
  ⟨630, 18, 8, 6, 86⟩,
  ⟨630, 20, 8, 6, 86⟩,
  ⟨630, 32, 8, 8, 54⟩,
  ⟨630, 34, 8, 8, 88⟩,
  ⟨630, 36, 8, 8, 88⟩,
  ⟨630, 48, 8, 8, 86⟩,
  ⟨630, 50, 8, 8, 106⟩,
  ⟨630, 52, 8, 8, 106⟩,
  ⟨630, 64, 8, 8, 54⟩,
  ⟨630, 66, 8, 8, 88⟩,
  ⟨630, 68, 8, 8, 88⟩,
  ⟨630, 80, 8, 8, 86⟩,
  ⟨630, 82, 8, 8, 106⟩,
  ⟨630, 84, 8, 8, 106⟩,
  ⟨630, 96, 6, 10, 86⟩,
  ⟨630, 98, 6, 10, 102⟩,
  ⟨630, 100, 6, 10, 102⟩,
  ⟨630, 112, 6, 10, 102⟩,
  ⟨630, 114, 6, 10, 108⟩,
  ⟨630, 116, 6, 10, 108⟩,
  ⟨630, 512, 8, 8, 54⟩,
  ⟨630, 514, 8, 8, 88⟩,
  ⟨630, 516, 8, 8, 88⟩,
  ⟨630, 528, 8, 8, 86⟩,
  ⟨630, 530, 8, 8, 106⟩,
  ⟨630, 532, 8, 8, 106⟩,
  ⟨630, 544, 6, 10, 86⟩,
  ⟨630, 546, 6, 10, 102⟩,
  ⟨630, 548, 6, 10, 102⟩,
  ⟨630, 560, 6, 10, 102⟩,
  ⟨630, 562, 6, 10, 108⟩,
  ⟨630, 564, 6, 10, 108⟩,
  ⟨630, 576, 6, 10, 86⟩,
  ⟨630, 578, 6, 10, 102⟩,
  ⟨630, 580, 6, 10, 102⟩,
  ⟨630, 592, 6, 10, 102⟩,
  ⟨630, 594, 6, 10, 108⟩,
  ⟨630, 596, 6, 10, 108⟩,
  ⟨630, 608, 4, 12, 94⟩,
  ⟨630, 610, 4, 12, 92⟩,
  ⟨630, 612, 4, 12, 92⟩,
  ⟨630, 624, 4, 12, 100⟩,
  ⟨630, 626, 4, 12, 90⟩,
  ⟨630, 628, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange630Keys : erdos1011PriceS10A6L5StarRange630Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange630Domain 630 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange630Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange630Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange630 {R J : Nat}
    (hR : 630 ≤ R ∧ R < 631) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange630Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange630Keys erdos1011PriceS10A6L5StarRange630Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange630

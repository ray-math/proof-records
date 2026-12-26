import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange631Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange631Table : List Erdos1011PriceWitness := [
  ⟨631, 1, 6, 6, 52⟩,
  ⟨631, 2, 6, 6, 52⟩,
  ⟨631, 4, 6, 4, 52⟩,
  ⟨631, 5, 6, 6, 84⟩,
  ⟨631, 16, 6, 4, 52⟩,
  ⟨631, 18, 6, 6, 84⟩,
  ⟨631, 20, 6, 6, 84⟩,
  ⟨631, 32, 6, 6, 52⟩,
  ⟨631, 33, 6, 8, 84⟩,
  ⟨631, 34, 6, 8, 84⟩,
  ⟨631, 36, 6, 6, 84⟩,
  ⟨631, 37, 6, 8, 106⟩,
  ⟨631, 48, 6, 6, 84⟩,
  ⟨631, 50, 6, 8, 106⟩,
  ⟨631, 52, 6, 8, 106⟩,
  ⟨631, 64, 6, 6, 52⟩,
  ⟨631, 65, 6, 8, 84⟩,
  ⟨631, 66, 6, 8, 84⟩,
  ⟨631, 68, 6, 6, 84⟩,
  ⟨631, 69, 6, 8, 106⟩,
  ⟨631, 80, 6, 6, 84⟩,
  ⟨631, 82, 6, 8, 106⟩,
  ⟨631, 84, 6, 8, 106⟩,
  ⟨631, 96, 6, 8, 84⟩,
  ⟨631, 97, 4, 10, 106⟩,
  ⟨631, 98, 4, 10, 106⟩,
  ⟨631, 100, 6, 8, 106⟩,
  ⟨631, 101, 4, 10, 116⟩,
  ⟨631, 112, 6, 8, 106⟩,
  ⟨631, 114, 4, 10, 116⟩,
  ⟨631, 116, 5, 10, 120⟩,
  ⟨631, 512, 6, 6, 52⟩,
  ⟨631, 513, 6, 8, 84⟩,
  ⟨631, 514, 6, 8, 84⟩,
  ⟨631, 516, 6, 6, 84⟩,
  ⟨631, 517, 6, 8, 106⟩,
  ⟨631, 528, 6, 6, 84⟩,
  ⟨631, 530, 6, 8, 106⟩,
  ⟨631, 532, 6, 8, 106⟩,
  ⟨631, 544, 6, 8, 84⟩,
  ⟨631, 545, 4, 10, 106⟩,
  ⟨631, 546, 4, 10, 106⟩,
  ⟨631, 548, 6, 8, 106⟩,
  ⟨631, 549, 4, 10, 116⟩,
  ⟨631, 560, 6, 8, 106⟩,
  ⟨631, 562, 4, 10, 116⟩,
  ⟨631, 564, 5, 10, 120⟩,
  ⟨631, 576, 6, 8, 84⟩,
  ⟨631, 577, 4, 10, 106⟩,
  ⟨631, 578, 4, 10, 106⟩,
  ⟨631, 580, 6, 8, 106⟩,
  ⟨631, 581, 4, 10, 116⟩,
  ⟨631, 592, 6, 8, 106⟩,
  ⟨631, 594, 4, 10, 116⟩,
  ⟨631, 596, 5, 10, 120⟩,
  ⟨631, 608, 4, 10, 104⟩,
  ⟨631, 609, 4, 12, 110⟩,
  ⟨631, 610, 4, 12, 110⟩,
  ⟨631, 612, 4, 10, 114⟩,
  ⟨631, 613, 4, 12, 112⟩,
  ⟨631, 624, 4, 10, 114⟩,
  ⟨631, 626, 4, 12, 112⟩,
  ⟨631, 628, 4, 12, 120⟩]

theorem erdos1011PriceS10A6L5StarRange631Keys : erdos1011PriceS10A6L5StarRange631Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange631Domain 631 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange631Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange631Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange631 {R J : Nat}
    (hR : 631 ≤ R ∧ R < 632) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange631Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange631Keys erdos1011PriceS10A6L5StarRange631Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange631

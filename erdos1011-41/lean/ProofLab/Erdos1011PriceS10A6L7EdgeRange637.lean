import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange637Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange637Table : List Erdos1011PriceWitness := [
  ⟨637, 1, 6, 4, 52⟩,
  ⟨637, 4, 6, 4, 52⟩,
  ⟨637, 5, 6, 6, 84⟩,
  ⟨637, 8, 6, 6, 52⟩,
  ⟨637, 9, 6, 6, 84⟩,
  ⟨637, 16, 6, 6, 52⟩,
  ⟨637, 17, 6, 6, 84⟩,
  ⟨637, 20, 6, 6, 84⟩,
  ⟨637, 21, 6, 8, 106⟩,
  ⟨637, 32, 6, 6, 52⟩,
  ⟨637, 33, 6, 6, 84⟩,
  ⟨637, 36, 6, 6, 84⟩,
  ⟨637, 37, 6, 8, 106⟩,
  ⟨637, 40, 6, 8, 84⟩,
  ⟨637, 41, 6, 8, 106⟩,
  ⟨637, 64, 6, 6, 52⟩,
  ⟨637, 68, 6, 6, 84⟩,
  ⟨637, 72, 6, 8, 84⟩,
  ⟨637, 80, 6, 8, 84⟩,
  ⟨637, 84, 6, 8, 106⟩,
  ⟨637, 512, 6, 6, 52⟩,
  ⟨637, 513, 6, 6, 84⟩,
  ⟨637, 516, 6, 6, 84⟩,
  ⟨637, 517, 6, 8, 106⟩,
  ⟨637, 520, 6, 8, 84⟩,
  ⟨637, 521, 6, 8, 106⟩,
  ⟨637, 528, 6, 8, 84⟩,
  ⟨637, 529, 6, 8, 106⟩,
  ⟨637, 532, 6, 8, 106⟩,
  ⟨637, 533, 5, 10, 120⟩,
  ⟨637, 544, 6, 8, 84⟩,
  ⟨637, 545, 6, 8, 106⟩,
  ⟨637, 548, 6, 8, 106⟩,
  ⟨637, 549, 5, 10, 120⟩,
  ⟨637, 552, 4, 10, 106⟩,
  ⟨637, 553, 4, 10, 116⟩,
  ⟨637, 576, 6, 8, 84⟩,
  ⟨637, 580, 6, 8, 106⟩,
  ⟨637, 584, 4, 10, 104⟩,
  ⟨637, 592, 4, 10, 106⟩,
  ⟨637, 596, 4, 10, 116⟩]

theorem erdos1011PriceS10A6L7EdgeRange637Keys : erdos1011PriceS10A6L7EdgeRange637Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange637Domain 637 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange637Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange637Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange637 {R J : Nat}
    (hR : 637 ≤ R ∧ R < 638) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange637Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange637Keys erdos1011PriceS10A6L7EdgeRange637Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange637

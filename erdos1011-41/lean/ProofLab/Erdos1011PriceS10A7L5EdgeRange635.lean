import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange635Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange635Table : List Erdos1011PriceWitness := [
  ⟨635, 1, 6, 6, 52⟩,
  ⟨635, 2, 6, 4, 52⟩,
  ⟨635, 8, 6, 4, 52⟩,
  ⟨635, 9, 6, 6, 84⟩,
  ⟨635, 10, 6, 6, 84⟩,
  ⟨635, 16, 6, 6, 52⟩,
  ⟨635, 18, 6, 6, 84⟩,
  ⟨635, 32, 6, 6, 52⟩,
  ⟨635, 33, 6, 8, 84⟩,
  ⟨635, 34, 6, 6, 84⟩,
  ⟨635, 40, 6, 6, 84⟩,
  ⟨635, 41, 6, 8, 106⟩,
  ⟨635, 42, 6, 8, 106⟩,
  ⟨635, 48, 6, 8, 84⟩,
  ⟨635, 50, 6, 8, 106⟩,
  ⟨635, 64, 6, 6, 52⟩,
  ⟨635, 65, 6, 8, 84⟩,
  ⟨635, 66, 6, 6, 84⟩,
  ⟨635, 72, 6, 6, 84⟩,
  ⟨635, 73, 6, 8, 106⟩,
  ⟨635, 74, 6, 8, 106⟩,
  ⟨635, 80, 6, 8, 84⟩,
  ⟨635, 82, 6, 8, 106⟩,
  ⟨635, 96, 6, 8, 84⟩,
  ⟨635, 97, 4, 10, 106⟩,
  ⟨635, 98, 6, 8, 106⟩,
  ⟨635, 104, 6, 8, 106⟩,
  ⟨635, 105, 4, 10, 116⟩,
  ⟨635, 106, 5, 10, 120⟩,
  ⟨635, 112, 4, 10, 106⟩,
  ⟨635, 114, 4, 10, 116⟩,
  ⟨635, 512, 6, 6, 52⟩,
  ⟨635, 513, 6, 8, 84⟩,
  ⟨635, 514, 6, 6, 84⟩,
  ⟨635, 520, 6, 6, 84⟩,
  ⟨635, 521, 6, 8, 106⟩,
  ⟨635, 522, 6, 8, 106⟩,
  ⟨635, 528, 6, 8, 84⟩,
  ⟨635, 530, 6, 8, 106⟩,
  ⟨635, 544, 6, 8, 84⟩,
  ⟨635, 545, 4, 10, 106⟩,
  ⟨635, 546, 6, 8, 106⟩,
  ⟨635, 552, 6, 8, 106⟩,
  ⟨635, 553, 4, 10, 116⟩,
  ⟨635, 554, 5, 10, 120⟩,
  ⟨635, 560, 4, 10, 106⟩,
  ⟨635, 562, 4, 10, 116⟩,
  ⟨635, 576, 6, 8, 84⟩,
  ⟨635, 577, 4, 10, 106⟩,
  ⟨635, 578, 6, 8, 106⟩,
  ⟨635, 584, 6, 8, 106⟩,
  ⟨635, 585, 4, 10, 116⟩,
  ⟨635, 586, 5, 10, 120⟩,
  ⟨635, 592, 4, 10, 106⟩,
  ⟨635, 594, 4, 10, 116⟩,
  ⟨635, 608, 4, 10, 104⟩,
  ⟨635, 609, 4, 12, 112⟩,
  ⟨635, 610, 4, 10, 114⟩,
  ⟨635, 616, 4, 10, 114⟩,
  ⟨635, 617, 4, 12, 116⟩,
  ⟨635, 618, 4, 12, 122⟩,
  ⟨635, 624, 4, 12, 112⟩,
  ⟨635, 626, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange635Keys : erdos1011PriceS10A7L5EdgeRange635Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange635Domain 635 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange635Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange635Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange635 {R J : Nat}
    (hR : 635 ≤ R ∧ R < 636) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange635Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange635Keys erdos1011PriceS10A7L5EdgeRange635Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange635

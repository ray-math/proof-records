import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange702Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange702Table : List Erdos1011PriceWitness := [
  ⟨702, 2, 6, 4, 52⟩,
  ⟨702, 4, 6, 6, 52⟩,
  ⟨702, 8, 6, 6, 52⟩,
  ⟨702, 10, 6, 6, 84⟩,
  ⟨702, 16, 6, 4, 52⟩,
  ⟨702, 18, 6, 6, 84⟩,
  ⟨702, 20, 6, 6, 84⟩,
  ⟨702, 32, 6, 6, 52⟩,
  ⟨702, 34, 6, 6, 84⟩,
  ⟨702, 36, 6, 8, 84⟩,
  ⟨702, 40, 6, 8, 84⟩,
  ⟨702, 42, 6, 8, 106⟩,
  ⟨702, 48, 6, 6, 84⟩,
  ⟨702, 50, 6, 8, 106⟩,
  ⟨702, 52, 6, 8, 106⟩,
  ⟨702, 128, 6, 6, 52⟩,
  ⟨702, 130, 6, 6, 84⟩,
  ⟨702, 132, 6, 8, 84⟩,
  ⟨702, 136, 6, 8, 84⟩,
  ⟨702, 138, 6, 8, 106⟩,
  ⟨702, 144, 6, 6, 84⟩,
  ⟨702, 146, 6, 8, 106⟩,
  ⟨702, 148, 6, 8, 106⟩,
  ⟨702, 160, 6, 8, 84⟩,
  ⟨702, 162, 6, 8, 106⟩,
  ⟨702, 164, 4, 10, 106⟩,
  ⟨702, 168, 4, 10, 106⟩,
  ⟨702, 170, 4, 10, 116⟩,
  ⟨702, 176, 6, 8, 106⟩,
  ⟨702, 178, 5, 10, 120⟩,
  ⟨702, 180, 4, 10, 116⟩,
  ⟨702, 512, 6, 6, 52⟩,
  ⟨702, 514, 6, 6, 84⟩,
  ⟨702, 516, 6, 8, 84⟩,
  ⟨702, 520, 6, 8, 84⟩,
  ⟨702, 522, 6, 8, 106⟩,
  ⟨702, 528, 6, 6, 84⟩,
  ⟨702, 530, 6, 8, 106⟩,
  ⟨702, 532, 6, 8, 106⟩,
  ⟨702, 544, 6, 8, 84⟩,
  ⟨702, 546, 6, 8, 106⟩,
  ⟨702, 548, 4, 10, 106⟩,
  ⟨702, 552, 4, 10, 106⟩,
  ⟨702, 554, 4, 10, 116⟩,
  ⟨702, 560, 6, 8, 106⟩,
  ⟨702, 562, 5, 10, 120⟩,
  ⟨702, 564, 4, 10, 116⟩,
  ⟨702, 640, 6, 8, 84⟩,
  ⟨702, 642, 6, 8, 106⟩,
  ⟨702, 644, 4, 10, 106⟩,
  ⟨702, 648, 4, 10, 106⟩,
  ⟨702, 650, 4, 10, 116⟩,
  ⟨702, 656, 6, 8, 106⟩,
  ⟨702, 658, 5, 10, 120⟩,
  ⟨702, 660, 4, 10, 116⟩,
  ⟨702, 672, 4, 10, 104⟩,
  ⟨702, 674, 4, 10, 114⟩,
  ⟨702, 676, 4, 12, 112⟩,
  ⟨702, 680, 4, 12, 112⟩,
  ⟨702, 682, 4, 12, 116⟩,
  ⟨702, 688, 4, 10, 114⟩,
  ⟨702, 690, 4, 12, 122⟩,
  ⟨702, 692, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange702Keys : erdos1011PriceS10A7L5EdgeRange702Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange702Domain 702 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange702Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange702Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange702 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 703) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange702Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange702Keys erdos1011PriceS10A7L5EdgeRange702Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange702

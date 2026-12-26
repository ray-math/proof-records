import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange691Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange691Table : List Erdos1011PriceWitness := [
  ⟨691, 1, 8, 8, 48⟩,
  ⟨691, 2, 8, 6, 48⟩,
  ⟨691, 16, 8, 6, 48⟩,
  ⟨691, 18, 6, 8, 80⟩,
  ⟨691, 32, 8, 8, 48⟩,
  ⟨691, 33, 6, 8, 80⟩,
  ⟨691, 34, 6, 8, 80⟩,
  ⟨691, 48, 6, 8, 80⟩,
  ⟨691, 50, 6, 8, 96⟩,
  ⟨691, 128, 8, 8, 48⟩,
  ⟨691, 129, 6, 8, 80⟩,
  ⟨691, 130, 6, 8, 80⟩,
  ⟨691, 144, 6, 8, 80⟩,
  ⟨691, 146, 6, 8, 96⟩,
  ⟨691, 160, 6, 8, 80⟩,
  ⟨691, 161, 6, 10, 96⟩,
  ⟨691, 162, 6, 10, 96⟩,
  ⟨691, 176, 6, 10, 96⟩,
  ⟨691, 178, 6, 10, 102⟩,
  ⟨691, 512, 8, 8, 48⟩,
  ⟨691, 513, 6, 8, 80⟩,
  ⟨691, 514, 6, 8, 80⟩,
  ⟨691, 528, 6, 8, 80⟩,
  ⟨691, 530, 6, 8, 96⟩,
  ⟨691, 544, 6, 8, 80⟩,
  ⟨691, 545, 6, 10, 96⟩,
  ⟨691, 546, 6, 10, 96⟩,
  ⟨691, 560, 6, 10, 96⟩,
  ⟨691, 562, 6, 10, 102⟩,
  ⟨691, 640, 6, 8, 80⟩,
  ⟨691, 641, 6, 10, 96⟩,
  ⟨691, 642, 6, 10, 96⟩,
  ⟨691, 656, 6, 10, 96⟩,
  ⟨691, 658, 6, 10, 102⟩,
  ⟨691, 672, 6, 10, 96⟩,
  ⟨691, 673, 4, 12, 104⟩,
  ⟨691, 674, 6, 12, 104⟩,
  ⟨691, 688, 6, 12, 104⟩,
  ⟨691, 690, 6, 12, 100⟩,
  ⟨692, 4, 10, 6, 48⟩,
  ⟨692, 16, 10, 6, 48⟩,
  ⟨692, 20, 8, 8, 76⟩,
  ⟨692, 32, 8, 10, 50⟩,
  ⟨692, 36, 8, 10, 76⟩,
  ⟨692, 48, 8, 10, 76⟩,
  ⟨692, 52, 8, 10, 86⟩,
  ⟨692, 128, 8, 10, 50⟩,
  ⟨692, 132, 8, 10, 76⟩,
  ⟨692, 144, 8, 10, 76⟩,
  ⟨692, 148, 8, 10, 86⟩,
  ⟨692, 160, 8, 10, 76⟩,
  ⟨692, 164, 8, 10, 88⟩,
  ⟨692, 176, 8, 10, 88⟩,
  ⟨692, 180, 8, 12, 84⟩,
  ⟨692, 512, 8, 10, 50⟩,
  ⟨692, 516, 8, 10, 76⟩,
  ⟨692, 528, 8, 10, 76⟩,
  ⟨692, 532, 8, 10, 86⟩,
  ⟨692, 544, 8, 10, 76⟩,
  ⟨692, 548, 8, 10, 88⟩,
  ⟨692, 560, 8, 10, 88⟩,
  ⟨692, 564, 8, 12, 84⟩,
  ⟨692, 640, 8, 10, 76⟩,
  ⟨692, 644, 8, 10, 88⟩,
  ⟨692, 656, 8, 10, 88⟩,
  ⟨692, 660, 8, 12, 84⟩,
  ⟨692, 672, 6, 12, 80⟩,
  ⟨692, 676, 4, 12, 80⟩,
  ⟨692, 688, 4, 12, 80⟩,
  ⟨692, 692, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange691Keys : erdos1011PriceS10A7L5EdgeRange691Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange691Domain 691 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange691Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange691Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange691 {R J : Nat}
    (hR : 691 ≤ R ∧ R < 693) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange691Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange691Keys erdos1011PriceS10A7L5EdgeRange691Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange691

import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange686Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange686Table : List Erdos1011PriceWitness := [
  ⟨686, 2, 8, 6, 48⟩,
  ⟨686, 4, 8, 8, 48⟩,
  ⟨686, 8, 8, 6, 48⟩,
  ⟨686, 10, 6, 8, 80⟩,
  ⟨686, 32, 8, 8, 48⟩,
  ⟨686, 34, 6, 8, 80⟩,
  ⟨686, 36, 6, 8, 80⟩,
  ⟨686, 40, 6, 8, 80⟩,
  ⟨686, 42, 6, 8, 96⟩,
  ⟨686, 128, 8, 8, 48⟩,
  ⟨686, 130, 6, 8, 80⟩,
  ⟨686, 132, 6, 8, 80⟩,
  ⟨686, 136, 6, 8, 80⟩,
  ⟨686, 138, 6, 8, 96⟩,
  ⟨686, 160, 6, 8, 80⟩,
  ⟨686, 162, 6, 10, 96⟩,
  ⟨686, 164, 6, 10, 96⟩,
  ⟨686, 168, 6, 10, 96⟩,
  ⟨686, 170, 6, 10, 102⟩,
  ⟨686, 512, 8, 8, 48⟩,
  ⟨686, 514, 6, 8, 80⟩,
  ⟨686, 516, 6, 8, 80⟩,
  ⟨686, 520, 6, 8, 80⟩,
  ⟨686, 522, 6, 8, 96⟩,
  ⟨686, 544, 6, 8, 80⟩,
  ⟨686, 546, 6, 10, 96⟩,
  ⟨686, 548, 6, 10, 96⟩,
  ⟨686, 552, 6, 10, 96⟩,
  ⟨686, 554, 6, 10, 102⟩,
  ⟨686, 640, 6, 8, 80⟩,
  ⟨686, 642, 6, 10, 96⟩,
  ⟨686, 644, 6, 10, 96⟩,
  ⟨686, 648, 6, 10, 96⟩,
  ⟨686, 650, 6, 10, 102⟩,
  ⟨686, 672, 6, 10, 96⟩,
  ⟨686, 674, 6, 12, 104⟩,
  ⟨686, 676, 4, 12, 104⟩,
  ⟨686, 680, 6, 12, 104⟩,
  ⟨686, 682, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange686Keys : erdos1011PriceS10A7L5EdgeRange686Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange686Domain 686 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange686Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange686Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange686 {R J : Nat}
    (hR : 686 ≤ R ∧ R < 687) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange686Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange686Keys erdos1011PriceS10A7L5EdgeRange686Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange686

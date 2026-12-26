import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange700Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange700Table : List Erdos1011PriceWitness := [
  ⟨700, 4, 8, 6, 48⟩,
  ⟨700, 8, 8, 8, 48⟩,
  ⟨700, 16, 8, 6, 48⟩,
  ⟨700, 20, 6, 8, 80⟩,
  ⟨700, 32, 8, 8, 48⟩,
  ⟨700, 36, 6, 8, 80⟩,
  ⟨700, 40, 6, 8, 80⟩,
  ⟨700, 48, 6, 8, 80⟩,
  ⟨700, 52, 6, 8, 96⟩,
  ⟨700, 128, 8, 8, 48⟩,
  ⟨700, 132, 6, 8, 80⟩,
  ⟨700, 136, 6, 8, 80⟩,
  ⟨700, 144, 6, 8, 80⟩,
  ⟨700, 148, 6, 8, 96⟩,
  ⟨700, 160, 6, 8, 80⟩,
  ⟨700, 164, 6, 10, 96⟩,
  ⟨700, 168, 6, 10, 96⟩,
  ⟨700, 176, 6, 10, 96⟩,
  ⟨700, 180, 6, 10, 102⟩,
  ⟨700, 512, 8, 8, 48⟩,
  ⟨700, 516, 6, 8, 80⟩,
  ⟨700, 520, 6, 8, 80⟩,
  ⟨700, 528, 6, 8, 80⟩,
  ⟨700, 532, 6, 8, 96⟩,
  ⟨700, 544, 6, 8, 80⟩,
  ⟨700, 548, 6, 10, 96⟩,
  ⟨700, 552, 6, 10, 96⟩,
  ⟨700, 560, 6, 10, 96⟩,
  ⟨700, 564, 6, 10, 102⟩,
  ⟨700, 640, 6, 8, 80⟩,
  ⟨700, 644, 6, 10, 96⟩,
  ⟨700, 648, 6, 10, 96⟩,
  ⟨700, 656, 6, 10, 96⟩,
  ⟨700, 660, 6, 10, 102⟩,
  ⟨700, 672, 6, 10, 96⟩,
  ⟨700, 676, 6, 12, 104⟩,
  ⟨700, 680, 4, 12, 104⟩,
  ⟨700, 688, 6, 12, 104⟩,
  ⟨700, 692, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange700Keys : erdos1011PriceS10A7L5EdgeRange700Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange700Domain 700 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange700Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange700Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange700 {R J : Nat}
    (hR : 700 ≤ R ∧ R < 701) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange700Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange700Keys erdos1011PriceS10A7L5EdgeRange700Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange700

import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange696Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange696Table : List Erdos1011PriceWitness := [
  ⟨696, 8, 8, 8, 46⟩,
  ⟨696, 16, 8, 8, 46⟩,
  ⟨696, 32, 8, 8, 46⟩,
  ⟨696, 40, 8, 10, 72⟩,
  ⟨696, 48, 8, 10, 72⟩,
  ⟨696, 128, 8, 8, 46⟩,
  ⟨696, 136, 8, 10, 72⟩,
  ⟨696, 144, 8, 10, 72⟩,
  ⟨696, 160, 8, 10, 72⟩,
  ⟨696, 168, 8, 10, 86⟩,
  ⟨696, 176, 8, 10, 86⟩,
  ⟨696, 512, 8, 8, 46⟩,
  ⟨696, 520, 8, 10, 72⟩,
  ⟨696, 528, 8, 10, 72⟩,
  ⟨696, 544, 8, 10, 72⟩,
  ⟨696, 552, 8, 10, 86⟩,
  ⟨696, 560, 8, 10, 86⟩,
  ⟨696, 640, 8, 10, 72⟩,
  ⟨696, 648, 8, 10, 86⟩,
  ⟨696, 656, 8, 10, 86⟩,
  ⟨696, 672, 6, 12, 82⟩,
  ⟨696, 680, 6, 12, 82⟩,
  ⟨696, 688, 6, 12, 82⟩,
  ⟨697, 1, 8, 6, 48⟩,
  ⟨697, 8, 8, 6, 48⟩,
  ⟨697, 9, 6, 8, 80⟩,
  ⟨697, 16, 8, 8, 48⟩,
  ⟨697, 32, 8, 8, 48⟩,
  ⟨697, 33, 6, 8, 80⟩,
  ⟨697, 40, 6, 8, 80⟩,
  ⟨697, 41, 6, 8, 96⟩,
  ⟨697, 48, 6, 8, 80⟩,
  ⟨697, 128, 8, 8, 48⟩,
  ⟨697, 129, 6, 8, 80⟩,
  ⟨697, 136, 6, 8, 80⟩,
  ⟨697, 137, 6, 8, 96⟩,
  ⟨697, 144, 6, 8, 80⟩,
  ⟨697, 160, 6, 8, 80⟩,
  ⟨697, 161, 6, 10, 96⟩,
  ⟨697, 168, 6, 10, 96⟩,
  ⟨697, 169, 6, 10, 102⟩,
  ⟨697, 176, 6, 10, 96⟩,
  ⟨697, 512, 8, 8, 48⟩,
  ⟨697, 513, 6, 8, 80⟩,
  ⟨697, 520, 6, 8, 80⟩,
  ⟨697, 521, 6, 8, 96⟩,
  ⟨697, 528, 6, 8, 80⟩,
  ⟨697, 544, 6, 8, 80⟩,
  ⟨697, 545, 6, 10, 96⟩,
  ⟨697, 552, 6, 10, 96⟩,
  ⟨697, 553, 6, 10, 102⟩,
  ⟨697, 560, 6, 10, 96⟩,
  ⟨697, 640, 6, 8, 80⟩,
  ⟨697, 641, 6, 10, 96⟩,
  ⟨697, 648, 6, 10, 96⟩,
  ⟨697, 649, 6, 10, 102⟩,
  ⟨697, 656, 6, 10, 96⟩,
  ⟨697, 672, 6, 10, 96⟩,
  ⟨697, 673, 6, 12, 104⟩,
  ⟨697, 680, 6, 12, 104⟩,
  ⟨697, 681, 6, 12, 100⟩,
  ⟨697, 688, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange696Keys : erdos1011PriceS10A7L5EdgeRange696Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange696Domain 696 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange696Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange696Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange696 {R J : Nat}
    (hR : 696 ≤ R ∧ R < 698) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange696Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange696Keys erdos1011PriceS10A7L5EdgeRange696Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange696

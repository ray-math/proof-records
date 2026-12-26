import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange728Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange728Table : List Erdos1011PriceWitness := [
  ⟨728, 8, 8, 8, 46⟩,
  ⟨728, 16, 8, 8, 46⟩,
  ⟨728, 64, 8, 8, 46⟩,
  ⟨728, 72, 8, 10, 72⟩,
  ⟨728, 80, 8, 10, 72⟩,
  ⟨728, 128, 8, 8, 46⟩,
  ⟨728, 136, 8, 10, 72⟩,
  ⟨728, 144, 8, 10, 72⟩,
  ⟨728, 192, 8, 10, 72⟩,
  ⟨728, 200, 8, 10, 86⟩,
  ⟨728, 208, 8, 10, 86⟩,
  ⟨728, 512, 8, 8, 46⟩,
  ⟨728, 520, 8, 10, 72⟩,
  ⟨728, 528, 8, 10, 72⟩,
  ⟨728, 576, 8, 10, 72⟩,
  ⟨728, 584, 8, 10, 86⟩,
  ⟨728, 592, 8, 10, 86⟩,
  ⟨728, 640, 8, 10, 72⟩,
  ⟨728, 648, 8, 10, 86⟩,
  ⟨728, 656, 8, 10, 86⟩,
  ⟨728, 704, 6, 12, 82⟩,
  ⟨728, 712, 6, 12, 82⟩,
  ⟨728, 720, 6, 12, 82⟩,
  ⟨729, 1, 8, 6, 48⟩,
  ⟨729, 8, 8, 6, 48⟩,
  ⟨729, 9, 6, 8, 80⟩,
  ⟨729, 16, 8, 8, 48⟩,
  ⟨729, 64, 8, 8, 48⟩,
  ⟨729, 65, 6, 8, 80⟩,
  ⟨729, 72, 6, 8, 80⟩,
  ⟨729, 73, 6, 8, 96⟩,
  ⟨729, 80, 6, 8, 80⟩,
  ⟨729, 128, 8, 8, 48⟩,
  ⟨729, 129, 6, 8, 80⟩,
  ⟨729, 136, 6, 8, 80⟩,
  ⟨729, 137, 6, 8, 96⟩,
  ⟨729, 144, 6, 8, 80⟩,
  ⟨729, 192, 6, 8, 80⟩,
  ⟨729, 193, 6, 10, 96⟩,
  ⟨729, 200, 6, 10, 96⟩,
  ⟨729, 201, 6, 10, 102⟩,
  ⟨729, 208, 6, 10, 96⟩,
  ⟨729, 512, 8, 8, 48⟩,
  ⟨729, 513, 6, 8, 80⟩,
  ⟨729, 520, 6, 8, 80⟩,
  ⟨729, 521, 6, 8, 96⟩,
  ⟨729, 528, 6, 8, 80⟩,
  ⟨729, 576, 6, 8, 80⟩,
  ⟨729, 577, 6, 10, 96⟩,
  ⟨729, 584, 6, 10, 96⟩,
  ⟨729, 585, 6, 10, 102⟩,
  ⟨729, 592, 6, 10, 96⟩,
  ⟨729, 640, 6, 8, 80⟩,
  ⟨729, 641, 6, 10, 96⟩,
  ⟨729, 648, 6, 10, 96⟩,
  ⟨729, 649, 6, 10, 102⟩,
  ⟨729, 656, 6, 10, 96⟩,
  ⟨729, 704, 6, 10, 96⟩,
  ⟨729, 705, 6, 12, 104⟩,
  ⟨729, 712, 6, 12, 104⟩,
  ⟨729, 713, 6, 12, 100⟩,
  ⟨729, 720, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange728Keys : erdos1011PriceS10A7L5EdgeRange728Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange728Domain 728 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange728Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange728Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange728 {R J : Nat}
    (hR : 728 ≤ R ∧ R < 730) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange728Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange728Keys erdos1011PriceS10A7L5EdgeRange728Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange728

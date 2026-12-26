import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange728Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange728Table : List Erdos1011PriceWitness := [
  ⟨728, 8, 8, 8, 44⟩,
  ⟨728, 16, 8, 6, 44⟩,
  ⟨728, 64, 8, 6, 42⟩,
  ⟨728, 72, 8, 8, 68⟩,
  ⟨728, 80, 8, 8, 68⟩,
  ⟨728, 128, 8, 8, 44⟩,
  ⟨728, 136, 8, 10, 70⟩,
  ⟨728, 144, 8, 8, 70⟩,
  ⟨728, 192, 8, 8, 68⟩,
  ⟨728, 200, 8, 10, 80⟩,
  ⟨728, 208, 8, 10, 80⟩,
  ⟨728, 512, 8, 8, 44⟩,
  ⟨728, 520, 8, 10, 70⟩,
  ⟨728, 528, 8, 8, 70⟩,
  ⟨728, 576, 8, 8, 68⟩,
  ⟨728, 584, 8, 10, 80⟩,
  ⟨728, 592, 8, 10, 80⟩,
  ⟨728, 640, 6, 10, 64⟩,
  ⟨728, 648, 6, 10, 74⟩,
  ⟨728, 656, 6, 10, 74⟩,
  ⟨728, 704, 6, 10, 74⟩,
  ⟨728, 712, 6, 10, 74⟩,
  ⟨728, 720, 6, 10, 76⟩,
  ⟨729, 1, 6, 6, 48⟩,
  ⟨729, 8, 6, 6, 48⟩,
  ⟨729, 9, 6, 8, 72⟩,
  ⟨729, 16, 8, 6, 46⟩,
  ⟨729, 17, 6, 6, 74⟩,
  ⟨729, 64, 8, 6, 46⟩,
  ⟨729, 72, 6, 6, 74⟩,
  ⟨729, 80, 6, 6, 76⟩,
  ⟨729, 128, 6, 8, 46⟩,
  ⟨729, 129, 6, 8, 72⟩,
  ⟨729, 136, 6, 8, 72⟩,
  ⟨729, 137, 6, 8, 88⟩,
  ⟨729, 144, 6, 8, 72⟩,
  ⟨729, 145, 6, 8, 88⟩,
  ⟨729, 192, 6, 8, 72⟩,
  ⟨729, 200, 6, 8, 88⟩,
  ⟨729, 208, 6, 8, 90⟩,
  ⟨729, 512, 6, 8, 46⟩,
  ⟨729, 513, 6, 8, 72⟩,
  ⟨729, 520, 6, 8, 72⟩,
  ⟨729, 521, 6, 8, 88⟩,
  ⟨729, 528, 6, 8, 72⟩,
  ⟨729, 529, 6, 8, 88⟩,
  ⟨729, 576, 6, 8, 72⟩,
  ⟨729, 584, 6, 8, 88⟩,
  ⟨729, 592, 6, 8, 90⟩,
  ⟨729, 640, 6, 8, 72⟩,
  ⟨729, 641, 4, 10, 86⟩,
  ⟨729, 648, 4, 10, 86⟩,
  ⟨729, 649, 4, 10, 86⟩,
  ⟨729, 656, 6, 10, 88⟩,
  ⟨729, 657, 4, 10, 90⟩,
  ⟨729, 704, 6, 10, 88⟩,
  ⟨729, 712, 4, 10, 90⟩,
  ⟨729, 720, 4, 10, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange728Keys : erdos1011PriceS10A6L7EdgeRange728Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange728Domain 728 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange728Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange728Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange728 {R J : Nat}
    (hR : 728 ≤ R ∧ R < 730) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange728Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange728Keys erdos1011PriceS10A6L7EdgeRange728Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange728

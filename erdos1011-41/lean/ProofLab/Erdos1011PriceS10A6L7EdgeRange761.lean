import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange761Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange761Table : List Erdos1011PriceWitness := [
  ⟨761, 1, 6, 4, 42⟩,
  ⟨761, 8, 6, 4, 42⟩,
  ⟨761, 9, 4, 6, 72⟩,
  ⟨761, 16, 6, 6, 42⟩,
  ⟨761, 17, 4, 6, 72⟩,
  ⟨761, 32, 6, 6, 42⟩,
  ⟨761, 33, 4, 6, 72⟩,
  ⟨761, 40, 4, 6, 72⟩,
  ⟨761, 41, 4, 6, 88⟩,
  ⟨761, 64, 6, 6, 42⟩,
  ⟨761, 72, 4, 6, 72⟩,
  ⟨761, 80, 4, 6, 72⟩,
  ⟨761, 128, 6, 6, 42⟩,
  ⟨761, 129, 4, 6, 72⟩,
  ⟨761, 136, 4, 6, 72⟩,
  ⟨761, 137, 4, 6, 88⟩,
  ⟨761, 144, 4, 6, 72⟩,
  ⟨761, 145, 4, 8, 88⟩,
  ⟨761, 160, 4, 6, 72⟩,
  ⟨761, 161, 4, 8, 88⟩,
  ⟨761, 168, 4, 8, 88⟩,
  ⟨761, 169, 4, 8, 98⟩,
  ⟨761, 192, 4, 6, 72⟩,
  ⟨761, 200, 4, 8, 88⟩,
  ⟨761, 208, 4, 8, 88⟩,
  ⟨761, 512, 6, 6, 42⟩,
  ⟨761, 513, 4, 6, 72⟩,
  ⟨761, 520, 4, 6, 72⟩,
  ⟨761, 521, 4, 6, 88⟩,
  ⟨761, 528, 4, 6, 72⟩,
  ⟨761, 529, 4, 8, 88⟩,
  ⟨761, 544, 4, 6, 72⟩,
  ⟨761, 545, 4, 8, 88⟩,
  ⟨761, 552, 4, 8, 88⟩,
  ⟨761, 553, 4, 8, 98⟩,
  ⟨761, 576, 4, 6, 72⟩,
  ⟨761, 584, 4, 8, 88⟩,
  ⟨761, 592, 4, 8, 88⟩,
  ⟨761, 640, 4, 6, 72⟩,
  ⟨761, 641, 4, 8, 88⟩,
  ⟨761, 648, 4, 8, 88⟩,
  ⟨761, 649, 4, 8, 98⟩,
  ⟨761, 656, 4, 8, 88⟩,
  ⟨761, 657, 4, 10, 100⟩,
  ⟨761, 672, 4, 8, 88⟩,
  ⟨761, 673, 4, 10, 100⟩,
  ⟨761, 680, 4, 10, 100⟩,
  ⟨761, 681, 4, 10, 104⟩,
  ⟨761, 704, 4, 8, 88⟩,
  ⟨761, 712, 4, 10, 100⟩,
  ⟨761, 720, 4, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange761Keys : erdos1011PriceS10A6L7EdgeRange761Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange761Domain 761 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange761Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange761Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange761 {R J : Nat}
    (hR : 761 ≤ R ∧ R < 762) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange761Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange761Keys erdos1011PriceS10A6L7EdgeRange761Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange761

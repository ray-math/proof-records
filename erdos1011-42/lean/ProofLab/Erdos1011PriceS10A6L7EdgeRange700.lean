import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange700Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange700Table : List Erdos1011PriceWitness := [
  ⟨700, 4, 6, 6, 44⟩,
  ⟨700, 8, 6, 6, 44⟩,
  ⟨700, 16, 6, 6, 44⟩,
  ⟨700, 20, 6, 8, 70⟩,
  ⟨700, 32, 6, 6, 44⟩,
  ⟨700, 36, 6, 6, 70⟩,
  ⟨700, 40, 6, 8, 70⟩,
  ⟨700, 128, 6, 6, 44⟩,
  ⟨700, 132, 6, 8, 70⟩,
  ⟨700, 136, 6, 8, 70⟩,
  ⟨700, 144, 6, 8, 70⟩,
  ⟨700, 148, 6, 8, 88⟩,
  ⟨700, 160, 6, 8, 70⟩,
  ⟨700, 164, 6, 8, 86⟩,
  ⟨700, 168, 6, 8, 88⟩,
  ⟨700, 512, 6, 6, 44⟩,
  ⟨700, 516, 6, 8, 70⟩,
  ⟨700, 520, 6, 8, 70⟩,
  ⟨700, 528, 6, 8, 70⟩,
  ⟨700, 532, 6, 8, 88⟩,
  ⟨700, 544, 6, 8, 70⟩,
  ⟨700, 548, 6, 8, 86⟩,
  ⟨700, 552, 6, 8, 88⟩,
  ⟨700, 640, 6, 8, 70⟩,
  ⟨700, 644, 6, 8, 88⟩,
  ⟨700, 648, 4, 10, 88⟩,
  ⟨700, 656, 4, 10, 88⟩,
  ⟨700, 660, 4, 10, 94⟩,
  ⟨700, 672, 6, 8, 88⟩,
  ⟨700, 676, 6, 10, 94⟩,
  ⟨700, 680, 4, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange700Keys : erdos1011PriceS10A6L7EdgeRange700Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange700Domain 700 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange700Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange700Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange700 {R J : Nat}
    (hR : 700 ≤ R ∧ R < 701) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange700Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange700Keys erdos1011PriceS10A6L7EdgeRange700Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange700

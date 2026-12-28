import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange702Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange702Table : List Erdos1011PriceWitness := [
  ⟨702, 2, 6, 4, 42⟩,
  ⟨702, 4, 6, 6, 42⟩,
  ⟨702, 8, 6, 6, 42⟩,
  ⟨702, 10, 4, 6, 72⟩,
  ⟨702, 16, 6, 6, 42⟩,
  ⟨702, 18, 4, 6, 72⟩,
  ⟨702, 20, 4, 6, 72⟩,
  ⟨702, 32, 6, 4, 42⟩,
  ⟨702, 34, 4, 6, 72⟩,
  ⟨702, 36, 4, 6, 72⟩,
  ⟨702, 40, 4, 6, 72⟩,
  ⟨702, 42, 4, 6, 88⟩,
  ⟨702, 128, 6, 6, 42⟩,
  ⟨702, 130, 4, 6, 72⟩,
  ⟨702, 132, 4, 6, 72⟩,
  ⟨702, 136, 4, 6, 72⟩,
  ⟨702, 138, 4, 8, 88⟩,
  ⟨702, 144, 4, 6, 72⟩,
  ⟨702, 146, 4, 8, 88⟩,
  ⟨702, 148, 4, 8, 88⟩,
  ⟨702, 160, 4, 6, 72⟩,
  ⟨702, 162, 4, 6, 88⟩,
  ⟨702, 164, 4, 8, 88⟩,
  ⟨702, 168, 4, 8, 88⟩,
  ⟨702, 170, 4, 8, 98⟩,
  ⟨702, 512, 6, 6, 42⟩,
  ⟨702, 514, 4, 6, 72⟩,
  ⟨702, 516, 4, 6, 72⟩,
  ⟨702, 520, 4, 6, 72⟩,
  ⟨702, 522, 4, 8, 88⟩,
  ⟨702, 528, 4, 6, 72⟩,
  ⟨702, 530, 4, 8, 88⟩,
  ⟨702, 532, 4, 8, 88⟩,
  ⟨702, 544, 4, 6, 72⟩,
  ⟨702, 546, 4, 6, 88⟩,
  ⟨702, 548, 4, 8, 88⟩,
  ⟨702, 552, 4, 8, 88⟩,
  ⟨702, 554, 4, 8, 98⟩,
  ⟨702, 640, 4, 6, 72⟩,
  ⟨702, 642, 4, 8, 88⟩,
  ⟨702, 644, 4, 8, 88⟩,
  ⟨702, 648, 4, 8, 88⟩,
  ⟨702, 650, 4, 10, 100⟩,
  ⟨702, 656, 4, 8, 88⟩,
  ⟨702, 658, 4, 10, 100⟩,
  ⟨702, 660, 4, 10, 100⟩,
  ⟨702, 672, 4, 8, 88⟩,
  ⟨702, 674, 4, 8, 98⟩,
  ⟨702, 676, 4, 10, 100⟩,
  ⟨702, 680, 4, 10, 100⟩,
  ⟨702, 682, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange702Keys : erdos1011PriceS10A6L7EdgeRange702Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange702Domain 702 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange702Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange702Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange702 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 703) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange702Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange702Keys erdos1011PriceS10A6L7EdgeRange702Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange702

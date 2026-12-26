import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange830Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange830Table : List Erdos1011PriceWitness := [
  ⟨830, 2, 6, 4, 42⟩,
  ⟨830, 4, 6, 6, 42⟩,
  ⟨830, 8, 6, 6, 42⟩,
  ⟨830, 10, 4, 6, 72⟩,
  ⟨830, 16, 6, 6, 42⟩,
  ⟨830, 18, 4, 6, 72⟩,
  ⟨830, 20, 4, 6, 72⟩,
  ⟨830, 32, 6, 4, 42⟩,
  ⟨830, 34, 4, 6, 72⟩,
  ⟨830, 36, 4, 6, 72⟩,
  ⟨830, 40, 4, 6, 72⟩,
  ⟨830, 42, 4, 6, 88⟩,
  ⟨830, 256, 6, 6, 42⟩,
  ⟨830, 258, 4, 6, 72⟩,
  ⟨830, 260, 4, 6, 72⟩,
  ⟨830, 264, 4, 6, 72⟩,
  ⟨830, 266, 4, 8, 88⟩,
  ⟨830, 272, 4, 6, 72⟩,
  ⟨830, 274, 4, 8, 88⟩,
  ⟨830, 276, 4, 8, 88⟩,
  ⟨830, 288, 4, 6, 72⟩,
  ⟨830, 290, 4, 6, 88⟩,
  ⟨830, 292, 4, 8, 88⟩,
  ⟨830, 296, 4, 8, 88⟩,
  ⟨830, 298, 4, 8, 98⟩,
  ⟨830, 512, 6, 6, 42⟩,
  ⟨830, 514, 4, 6, 72⟩,
  ⟨830, 516, 4, 6, 72⟩,
  ⟨830, 520, 4, 6, 72⟩,
  ⟨830, 522, 4, 8, 88⟩,
  ⟨830, 528, 4, 6, 72⟩,
  ⟨830, 530, 4, 8, 88⟩,
  ⟨830, 532, 4, 8, 88⟩,
  ⟨830, 544, 4, 6, 72⟩,
  ⟨830, 546, 4, 6, 88⟩,
  ⟨830, 548, 4, 8, 88⟩,
  ⟨830, 552, 4, 8, 88⟩,
  ⟨830, 554, 4, 8, 98⟩,
  ⟨830, 768, 4, 6, 72⟩,
  ⟨830, 770, 4, 8, 88⟩,
  ⟨830, 772, 4, 8, 88⟩,
  ⟨830, 776, 4, 8, 88⟩,
  ⟨830, 778, 4, 10, 100⟩,
  ⟨830, 784, 4, 8, 88⟩,
  ⟨830, 786, 4, 10, 100⟩,
  ⟨830, 788, 4, 10, 100⟩,
  ⟨830, 800, 4, 8, 88⟩,
  ⟨830, 802, 4, 8, 98⟩,
  ⟨830, 804, 4, 10, 100⟩,
  ⟨830, 808, 4, 10, 100⟩,
  ⟨830, 810, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange830Keys : erdos1011PriceS10A6L7EdgeRange830Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange830Domain 830 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange830Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange830Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange830 {R J : Nat}
    (hR : 830 ≤ R ∧ R < 831) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange830Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange830Keys erdos1011PriceS10A6L7EdgeRange830Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange830

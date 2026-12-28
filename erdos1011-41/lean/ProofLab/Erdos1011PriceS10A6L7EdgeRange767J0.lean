import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange767J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 580))
def erdos1011PriceS10A6L7EdgeRange767J0Table : List Erdos1011PriceWitness := [
  ⟨767, 1, 3, 3, 36⟩,
  ⟨767, 2, 3, 3, 36⟩,
  ⟨767, 4, 3, 3, 36⟩,
  ⟨767, 5, 3, 5, 60⟩,
  ⟨767, 8, 3, 3, 36⟩,
  ⟨767, 9, 3, 5, 60⟩,
  ⟨767, 10, 3, 5, 60⟩,
  ⟨767, 16, 3, 3, 36⟩,
  ⟨767, 17, 3, 5, 60⟩,
  ⟨767, 18, 3, 5, 60⟩,
  ⟨767, 20, 3, 5, 60⟩,
  ⟨767, 21, 3, 6, 82⟩,
  ⟨767, 32, 3, 3, 36⟩,
  ⟨767, 33, 3, 5, 60⟩,
  ⟨767, 34, 3, 5, 60⟩,
  ⟨767, 36, 3, 5, 60⟩,
  ⟨767, 37, 3, 6, 82⟩,
  ⟨767, 40, 3, 5, 60⟩,
  ⟨767, 41, 3, 6, 82⟩,
  ⟨767, 42, 3, 6, 82⟩,
  ⟨767, 64, 3, 3, 36⟩,
  ⟨767, 66, 3, 5, 60⟩,
  ⟨767, 68, 3, 5, 60⟩,
  ⟨767, 72, 3, 5, 60⟩,
  ⟨767, 74, 3, 6, 82⟩,
  ⟨767, 80, 3, 5, 60⟩,
  ⟨767, 82, 3, 6, 82⟩,
  ⟨767, 84, 3, 6, 82⟩,
  ⟨767, 128, 3, 3, 36⟩,
  ⟨767, 129, 3, 5, 60⟩,
  ⟨767, 130, 3, 5, 60⟩,
  ⟨767, 132, 3, 5, 60⟩,
  ⟨767, 133, 3, 7, 82⟩,
  ⟨767, 136, 3, 5, 60⟩,
  ⟨767, 137, 3, 6, 82⟩,
  ⟨767, 138, 3, 7, 82⟩,
  ⟨767, 144, 3, 5, 60⟩,
  ⟨767, 145, 3, 6, 82⟩,
  ⟨767, 146, 3, 6, 82⟩,
  ⟨767, 148, 3, 7, 82⟩,
  ⟨767, 149, 3, 8, 100⟩,
  ⟨767, 160, 3, 5, 60⟩,
  ⟨767, 161, 3, 7, 82⟩,
  ⟨767, 162, 3, 6, 82⟩,
  ⟨767, 164, 3, 6, 82⟩,
  ⟨767, 165, 3, 8, 100⟩,
  ⟨767, 168, 3, 7, 82⟩,
  ⟨767, 169, 3, 8, 100⟩,
  ⟨767, 170, 3, 8, 100⟩,
  ⟨767, 192, 3, 5, 60⟩,
  ⟨767, 194, 3, 7, 82⟩,
  ⟨767, 196, 3, 6, 82⟩,
  ⟨767, 200, 3, 6, 82⟩,
  ⟨767, 202, 3, 8, 100⟩,
  ⟨767, 208, 3, 7, 82⟩,
  ⟨767, 210, 3, 8, 100⟩,
  ⟨767, 212, 3, 8, 100⟩,
  ⟨767, 512, 3, 3, 36⟩,
  ⟨767, 513, 3, 5, 60⟩,
  ⟨767, 514, 3, 5, 60⟩,
  ⟨767, 516, 3, 5, 60⟩,
  ⟨767, 517, 3, 7, 82⟩,
  ⟨767, 520, 3, 5, 60⟩,
  ⟨767, 521, 3, 6, 82⟩,
  ⟨767, 522, 3, 7, 82⟩,
  ⟨767, 528, 3, 5, 60⟩,
  ⟨767, 529, 3, 6, 82⟩,
  ⟨767, 530, 3, 6, 82⟩,
  ⟨767, 532, 3, 7, 82⟩,
  ⟨767, 533, 3, 8, 100⟩,
  ⟨767, 544, 3, 5, 60⟩,
  ⟨767, 545, 3, 7, 82⟩,
  ⟨767, 546, 3, 6, 82⟩,
  ⟨767, 548, 3, 6, 82⟩,
  ⟨767, 549, 3, 8, 100⟩,
  ⟨767, 552, 3, 7, 82⟩,
  ⟨767, 553, 3, 8, 100⟩,
  ⟨767, 554, 3, 8, 100⟩,
  ⟨767, 576, 3, 5, 60⟩,
  ⟨767, 578, 3, 7, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange767J0Keys : erdos1011PriceS10A6L7EdgeRange767J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange767J0Domain 767 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange767J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange767J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange767J0 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 580)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange767J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange767J0Keys erdos1011PriceS10A6L7EdgeRange767J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange767J0

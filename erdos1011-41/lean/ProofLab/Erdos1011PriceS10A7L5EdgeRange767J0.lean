import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange767J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS10A7L5EdgeRange767J0Table : List Erdos1011PriceWitness := [
  ⟨767, 1, 3, 3, 36⟩,
  ⟨767, 2, 3, 3, 36⟩,
  ⟨767, 4, 3, 3, 36⟩,
  ⟨767, 5, 3, 5, 60⟩,
  ⟨767, 8, 3, 3, 36⟩,
  ⟨767, 9, 3, 5, 60⟩,
  ⟨767, 10, 3, 5, 60⟩,
  ⟨767, 16, 3, 3, 36⟩,
  ⟨767, 18, 3, 5, 60⟩,
  ⟨767, 20, 3, 5, 60⟩,
  ⟨767, 32, 3, 3, 36⟩,
  ⟨767, 33, 3, 5, 60⟩,
  ⟨767, 34, 3, 5, 60⟩,
  ⟨767, 36, 3, 5, 60⟩,
  ⟨767, 37, 3, 7, 82⟩,
  ⟨767, 40, 3, 5, 60⟩,
  ⟨767, 41, 3, 7, 82⟩,
  ⟨767, 42, 3, 7, 82⟩,
  ⟨767, 48, 3, 5, 60⟩,
  ⟨767, 50, 3, 7, 82⟩,
  ⟨767, 52, 3, 7, 82⟩,
  ⟨767, 64, 3, 3, 36⟩,
  ⟨767, 65, 3, 5, 60⟩,
  ⟨767, 66, 3, 5, 60⟩,
  ⟨767, 68, 3, 5, 60⟩,
  ⟨767, 69, 3, 7, 82⟩,
  ⟨767, 72, 3, 5, 60⟩,
  ⟨767, 73, 3, 7, 82⟩,
  ⟨767, 74, 3, 7, 82⟩,
  ⟨767, 80, 3, 5, 60⟩,
  ⟨767, 82, 3, 7, 82⟩,
  ⟨767, 84, 3, 7, 82⟩,
  ⟨767, 96, 3, 5, 60⟩,
  ⟨767, 97, 3, 7, 82⟩,
  ⟨767, 98, 3, 7, 82⟩,
  ⟨767, 100, 3, 7, 82⟩,
  ⟨767, 101, 3, 8, 101⟩,
  ⟨767, 104, 3, 7, 82⟩,
  ⟨767, 105, 3, 8, 101⟩,
  ⟨767, 106, 3, 8, 101⟩,
  ⟨767, 112, 3, 7, 82⟩,
  ⟨767, 114, 3, 8, 101⟩,
  ⟨767, 116, 3, 8, 101⟩,
  ⟨767, 128, 3, 3, 36⟩,
  ⟨767, 129, 3, 5, 60⟩,
  ⟨767, 130, 3, 5, 60⟩,
  ⟨767, 132, 3, 5, 60⟩,
  ⟨767, 133, 3, 7, 82⟩,
  ⟨767, 136, 3, 5, 60⟩,
  ⟨767, 137, 3, 7, 82⟩,
  ⟨767, 138, 3, 7, 82⟩,
  ⟨767, 144, 3, 5, 60⟩,
  ⟨767, 146, 3, 7, 82⟩,
  ⟨767, 148, 3, 7, 82⟩,
  ⟨767, 160, 3, 5, 60⟩,
  ⟨767, 161, 3, 7, 82⟩,
  ⟨767, 162, 3, 7, 82⟩,
  ⟨767, 164, 3, 7, 82⟩,
  ⟨767, 165, 3, 8, 101⟩,
  ⟨767, 168, 3, 7, 82⟩,
  ⟨767, 169, 3, 8, 101⟩,
  ⟨767, 170, 3, 8, 101⟩,
  ⟨767, 176, 3, 7, 82⟩,
  ⟨767, 178, 3, 8, 101⟩,
  ⟨767, 180, 3, 8, 101⟩,
  ⟨767, 192, 3, 5, 60⟩,
  ⟨767, 193, 3, 7, 82⟩,
  ⟨767, 194, 3, 7, 82⟩,
  ⟨767, 196, 3, 7, 82⟩,
  ⟨767, 197, 3, 8, 101⟩,
  ⟨767, 200, 3, 7, 82⟩,
  ⟨767, 201, 3, 8, 101⟩,
  ⟨767, 202, 3, 8, 101⟩,
  ⟨767, 208, 3, 7, 82⟩,
  ⟨767, 210, 3, 8, 101⟩,
  ⟨767, 212, 3, 8, 101⟩,
  ⟨767, 224, 3, 7, 82⟩,
  ⟨767, 225, 3, 8, 102⟩,
  ⟨767, 226, 3, 8, 102⟩,
  ⟨767, 228, 3, 8, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange767J0Keys : erdos1011PriceS10A7L5EdgeRange767J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange767J0Domain 767 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange767J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange767J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange767J0 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange767J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange767J0Keys erdos1011PriceS10A7L5EdgeRange767J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange767J0

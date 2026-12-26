import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange736Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange736Table : List Erdos1011PriceWitness := [
  ⟨736, 32, 8, 8, 32⟩,
  ⟨736, 64, 8, 8, 32⟩,
  ⟨736, 96, 8, 10, 52⟩,
  ⟨736, 128, 8, 8, 32⟩,
  ⟨736, 160, 8, 10, 52⟩,
  ⟨736, 192, 8, 10, 52⟩,
  ⟨736, 224, 8, 12, 60⟩,
  ⟨736, 512, 8, 8, 32⟩,
  ⟨736, 544, 8, 10, 52⟩,
  ⟨736, 576, 8, 10, 52⟩,
  ⟨736, 608, 8, 12, 60⟩,
  ⟨736, 640, 8, 10, 52⟩,
  ⟨736, 672, 8, 12, 60⟩,
  ⟨736, 704, 8, 12, 60⟩,
  ⟨736, 736, 0, 14, 56⟩,
  ⟨737, 1, 8, 6, 38⟩,
  ⟨737, 32, 8, 8, 40⟩,
  ⟨737, 33, 8, 8, 64⟩,
  ⟨737, 64, 8, 8, 40⟩,
  ⟨737, 65, 8, 8, 64⟩,
  ⟨737, 96, 6, 10, 68⟩,
  ⟨737, 97, 6, 10, 78⟩,
  ⟨737, 128, 8, 8, 40⟩,
  ⟨737, 129, 8, 8, 64⟩,
  ⟨737, 160, 6, 10, 68⟩,
  ⟨737, 161, 6, 10, 78⟩,
  ⟨737, 192, 6, 10, 68⟩,
  ⟨737, 193, 6, 10, 78⟩,
  ⟨737, 224, 6, 10, 78⟩,
  ⟨737, 225, 6, 12, 78⟩,
  ⟨737, 512, 8, 8, 40⟩,
  ⟨737, 513, 8, 8, 64⟩,
  ⟨737, 544, 6, 10, 68⟩,
  ⟨737, 545, 6, 10, 78⟩,
  ⟨737, 576, 6, 10, 68⟩,
  ⟨737, 577, 6, 10, 78⟩,
  ⟨737, 608, 6, 10, 78⟩,
  ⟨737, 609, 6, 12, 78⟩,
  ⟨737, 640, 6, 10, 68⟩,
  ⟨737, 641, 6, 10, 78⟩,
  ⟨737, 672, 6, 10, 78⟩,
  ⟨737, 673, 6, 12, 78⟩,
  ⟨737, 704, 6, 10, 78⟩,
  ⟨737, 705, 6, 12, 78⟩,
  ⟨737, 736, 4, 12, 74⟩,
  ⟨737, 737, 0, 12, 70⟩,
  ⟨738, 2, 8, 6, 38⟩,
  ⟨738, 32, 8, 8, 40⟩,
  ⟨738, 34, 8, 8, 64⟩,
  ⟨738, 64, 8, 8, 40⟩,
  ⟨738, 66, 8, 8, 64⟩,
  ⟨738, 96, 6, 10, 68⟩,
  ⟨738, 98, 6, 10, 78⟩,
  ⟨738, 128, 8, 8, 40⟩,
  ⟨738, 130, 8, 8, 64⟩,
  ⟨738, 160, 6, 10, 68⟩,
  ⟨738, 162, 6, 10, 78⟩,
  ⟨738, 192, 6, 10, 68⟩,
  ⟨738, 194, 6, 10, 78⟩,
  ⟨738, 224, 6, 10, 78⟩,
  ⟨738, 226, 6, 12, 78⟩,
  ⟨738, 512, 8, 8, 40⟩,
  ⟨738, 514, 8, 8, 64⟩,
  ⟨738, 544, 6, 10, 68⟩,
  ⟨738, 546, 6, 10, 78⟩,
  ⟨738, 576, 6, 10, 68⟩,
  ⟨738, 578, 6, 10, 78⟩,
  ⟨738, 608, 6, 10, 78⟩,
  ⟨738, 610, 6, 12, 78⟩,
  ⟨738, 640, 6, 10, 68⟩,
  ⟨738, 642, 6, 10, 78⟩,
  ⟨738, 672, 6, 10, 78⟩,
  ⟨738, 674, 6, 12, 78⟩,
  ⟨738, 704, 6, 10, 78⟩,
  ⟨738, 706, 6, 12, 78⟩,
  ⟨738, 736, 4, 12, 74⟩,
  ⟨738, 738, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange736Keys : erdos1011PriceS10A7L5EdgeRange736Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange736Domain 736 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange736Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange736Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange736 {R J : Nat}
    (hR : 736 ≤ R ∧ R < 739) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange736Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange736Keys erdos1011PriceS10A7L5EdgeRange736Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange736

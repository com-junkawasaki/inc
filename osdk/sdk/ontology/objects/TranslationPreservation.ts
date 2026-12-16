import type { PropertyDef as $PropertyDef } from '@osdk/client';
import { $osdkMetadata } from '../../OntologyMetadata.js';
import type { $ExpectedClientVersion } from '../../OntologyMetadata.js';
import type { DependentContext } from './DependentContext.js';
import type {
  PropertyKeys as $PropertyKeys,
  ObjectTypeDefinition as $ObjectTypeDefinition,
  ObjectMetadata as $ObjectMetadata,
} from '@osdk/client';
import type {
  ObjectSet as $ObjectSet,
  Osdk as $Osdk,
  OsdkObject as $OsdkObject,
  PropertyValueWireToClient as $PropType,
  SingleLinkAccessor as $SingleLinkAccessor,
} from '@osdk/client';

export namespace TranslationPreservation {
  export type PropertyKeys =
    | 'canonicalTargetId'
    | 'createdAt'
    | 'egressPermitted'
    | 'executionMode'
    | 'governanceStatus'
    | 'hypothesisCount'
    | 'ontologyVerificationState'
    | 'preservesIncidence'
    | 'preservesResonance'
    | 'repositoryAnchorId'
    | 'sourceStructure'
    | 'targetStructure'
    | 'translationId'
    | 'updatedAt'
    | 'validationDigest';

  export interface Links {
    readonly mappedContexts: DependentContext.ObjectSet;
  }

  export interface Props {
    /**
     *   property status: active
     *
     *   display name: 'CanonicalTargetId'
     */
    readonly canonicalTargetId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'CreatedAt'
     */
    readonly createdAt: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'EgressPermitted'
     */
    readonly egressPermitted: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ExecutionMode'
     */
    readonly executionMode: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'GovernanceStatus'
     */
    readonly governanceStatus: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'HypothesisCount'
     */
    readonly hypothesisCount: $PropType['integer'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'OntologyVerificationState'
     */
    readonly ontologyVerificationState: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'PreservesIncidence'
     */
    readonly preservesIncidence: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'PreservesResonance'
     */
    readonly preservesResonance: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'RepositoryAnchorId'
     */
    readonly repositoryAnchorId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'SourceStructure'
     */
    readonly sourceStructure: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'TargetStructure'
     */
    readonly targetStructure: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'TranslationId'
     */
    readonly translationId: $PropType['string'];
    /**
     *   property status: active
     *
     *   display name: 'UpdatedAt'
     */
    readonly updatedAt: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ValidationDigest'
     */
    readonly validationDigest: $PropType['string'] | undefined;
  }
  export type StrictProps = Props;

  export interface ObjectSet extends $ObjectSet<TranslationPreservation, TranslationPreservation.ObjectSet> {}

  export type OsdkInstance<
    OPTIONS extends never | '$rid' = never,
    K extends keyof TranslationPreservation.Props = keyof TranslationPreservation.Props,
  > = $Osdk.Instance<TranslationPreservation, OPTIONS, K>;

  /** @deprecated use OsdkInstance */
  export type OsdkObject<
    OPTIONS extends never | '$rid' = never,
    K extends keyof TranslationPreservation.Props = keyof TranslationPreservation.Props,
  > = OsdkInstance<OPTIONS, K>;
}

export interface TranslationPreservation extends $ObjectTypeDefinition {
  osdkMetadata: typeof $osdkMetadata;
  type: 'object';
  apiName: 'TranslationPreservation';
  primaryKeyApiName: 'translationId';
  primaryKeyType: 'string';
  __DefinitionMetadata?: {
    objectSet: TranslationPreservation.ObjectSet;
    props: TranslationPreservation.Props;
    linksType: TranslationPreservation.Links;
    strictProps: TranslationPreservation.StrictProps;
    requiredProps: 'translationId';
    apiName: 'TranslationPreservation';
    description: 'A record of a translation between incidence structures that preserves or reflects structure.';
    displayName: 'Translation Preservation';
    icon: {
      type: 'blueprint';
      color: '#2D72D2';
      name: 'cube';
    };
    implements: [];
    interfaceMap: {
      'gov.DomainGovernedArtifact': {};
    };
    inverseInterfaceMap: {
      'gov.DomainGovernedArtifact': {};
    };
    links: {
      mappedContexts: $ObjectMetadata.Link<DependentContext, true>;
    };
    pluralDisplayName: '';
    primaryKeyApiName: 'translationId';
    primaryKeyType: 'string';
    properties: {
      /**
       *   property status: active
       *
       *   display name: 'CanonicalTargetId'
       */
      canonicalTargetId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'CreatedAt'
       */
      createdAt: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'EgressPermitted'
       */
      egressPermitted: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ExecutionMode'
       */
      executionMode: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'GovernanceStatus'
       */
      governanceStatus: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'HypothesisCount'
       */
      hypothesisCount: $PropertyDef<'integer', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'OntologyVerificationState'
       */
      ontologyVerificationState: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'PreservesIncidence'
       */
      preservesIncidence: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'PreservesResonance'
       */
      preservesResonance: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'RepositoryAnchorId'
       */
      repositoryAnchorId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'SourceStructure'
       */
      sourceStructure: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'TargetStructure'
       */
      targetStructure: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'TranslationId'
       */
      translationId: $PropertyDef<'string', 'non-nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'UpdatedAt'
       */
      updatedAt: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ValidationDigest'
       */
      validationDigest: $PropertyDef<'string', 'nullable', 'single'>;
    };
    rid: 'ri.TranslationPreservation';
    status: 'ACTIVE';
    titleProperty: 'translationId';
    type: 'object';
    visibility: undefined;
  };
}

export const TranslationPreservation = {
  type: 'object',
  apiName: 'TranslationPreservation',
  osdkMetadata: $osdkMetadata,
  primaryKeyApiName: 'translationId',
  primaryKeyType: 'string',
  internalDoNotUseMetadata: {
    rid: 'ri.TranslationPreservation',
  },
} satisfies TranslationPreservation & { internalDoNotUseMetadata: { rid: string } } as TranslationPreservation;
